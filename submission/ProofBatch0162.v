From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0009 ProofBatch0006 ProofBatch0020 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0040 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0007 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0004 ProofBatch0008 ProofBatch0001 ProofBatch0054 ProofBatch0051 ProofBatch0025 ProofBatch0072 ProofBatch0029 ProofBatch0014 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0018 ProofBatch0150 ProofBatch0079 ProofBatch0073 ProofBatch0152 ProofBatch0063 ProofBatch0081 ProofBatch0161 ProofBatch0034 ProofBatch0052 ProofBatch0041 ProofBatch0154 ProofBatch0156 ProofBatch0155 ProofBatch0158 ProofBatch0095 ProofBatch0120 ProofBatch0119 ProofBatch0112 ProofBatch0153 ProofBatch0157 ProofBatch0159 ProofBatch0160 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0019 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0066 ProofBatch0126 ProofBatch0138 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0151 ProofBatch0083 ProofBatch0106 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0077 ProofBatch0127 ProofBatch0147 ProofBatch0148 ProofBatch0080 ProofBatch0142 ProofBatch0122 ProofBatch0082 ProofBatch0053 ProofBatch0139 ProofBatch0089 ProofBatch0129 ProofBatch0121 ProofBatch0116 ProofBatch0144 ProofBatch0087 ProofBatch0086 ProofBatch0135 ProofBatch0061 ProofBatch0070 ProofBatch0125 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0062 ProofBatch0140 ProofBatch0118 ProofBatch0130 ProofBatch0113 ProofBatch0111 ProofBatch0049 ProofBatch0117 ProofBatch0050 ProofBatch0128 ProofBatch0105 ProofBatch0094 ProofBatch0096 ProofBatch0124 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0107 ProofBatch0098 ProofBatch0064 ProofBatch0102 ProofBatch0108 ProofBatch0101 ProofBatch0131 ProofBatch0136 ProofBatch0149 ProofBatch0103 ProofBatch0104 ProofBatch0141 ProofBatch0145.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From InitE Require Parameters.
From Galette.cakeml.semantics Require ast.

Module QdXn.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Ltac member:=apply Yk62;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import QdXl QdXj QdXm QdXk QdXf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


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
Local Ltac put_with T:=seq ltac:(eapply(Yk6I s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgO:=eapply(Yk70 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6a].
Local Ltac u256_at:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7V s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|eapply(Yk7X s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YciZ k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7H;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlFf s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlFd s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);inside.
Lemma YlFm:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk71 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6b]).
eapply(YlFe s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk74 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(eapply YlFl;known)ltac:(eapply Yk7L;known).
vd plus_nine.
eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);[inside|vt].
eapply(YlFi s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply Yk6t;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6o).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with YgO. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(YlFj s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|vt].
vd ltac:(eapply Yk7Z;known).
vb ltac:(eapply YlFk;known)ltac:(eapply Yk7C;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YlFa YlFQ YlFR eq_refl YlFS);inside.
Qed.
End Encoding.
End QdXn.

Module QdXo.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Ltac member:=apply Yk62;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbl QdXf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb(YaG mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b(set_locals ls(dec_clock s))target t ->Post t.
Lemma YlFn E I g p J rest:mark(Seq(While g p)rest)=false ->mark(While g p)=false ->
excludes_site mark allow rest=true ->withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J(fun _=>True) ->withinb I J=true ->visit I p ->visit E(Seq(While g p)rest).
Proof.
intros Sn Wn Off A Op Tp B V s S t Rch.
destruct(Ya2 _ _ _ _ Rch)as[(Eq&_)|(q&u&C&Tail)];[congruence|].
inversion C;subst.
2:
{ match goal with Run:evaluate _=(None,_)|-_=>
pose proof(YQ _ _ _ _ Run(proj1(proj1 S)))as M;pose proof(YaT _ _ Good _ _ _ _(proj1 M)Off Tail);congruence end. }
clear C Rch;rename u into s;apply(Yk6F s1 hp rows R out Q records zones d0 I E s A)in S.
remember(clock s)as fuel eqn:Hf;revert s Hf S Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(Yk67 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[congruence|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ p Op _ _ _ Run)as Fl;
destruct Alt as[->| ->];[refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(Yk6F s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))|contradiction Fl]end.
Qed.
End Encoding.
End QdXo.

Module QdXp.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import Qbl QdGu QdXn QdXo QdXk QdXf QdXi QdXh QdXj.
Definition YlFo(f:funname):= (YlFT f||YlFR f||bool_decide(f=strlit "sorted_keys32"))%bool.
Lemma YhAb:List.forallb(YaG account_mark YlFo)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlFp {F}(en:state 64 F):=YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yk6e s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yk5Z s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(Ya2 _ _ _ _ Reach)as[(_&Eq)|(q&y&C&Tail)].
- subst u;intros x z v At Run;exact(YlFm X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run).
- let k:=eval hnf in(Yh guestFn_bal_encode_account)in change(Yh guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaT account_mark YlFo YhAb a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
End QdXp.

Module QdXq.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QhI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QJ QmH QdXg.
Section SiteContracts.
Context {F:Type}(root:prog 64)(start:state 64 F).
Theorem body_ok T n f Sp ps body sh:(forall s,reached root start body s ->specs_ok body s T) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true ->
(forall vs w kx kr,List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->
goes T n body(entry_env ps vs)w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr) ->spec_ok root start f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr At M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
assert(En:env_is s(entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound body s T n(Ts s At)body s _ w 0 _ _ _ _(reached_root _ _)M En W(H vs w kx kr Sh S0)r t k E Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;destruct Out as(l&w' &_&_&Q);exact Q.
Qed.
Theorem goes_work T d p(s:state 64 F)l n:specs_ok root start T ->reached root start p s ->mapped s ->env_is s l ->
(forall w,YM1 s w ->goes T d p l w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->Qc9.YbL s p n.
Proof.
intros Ts At M E H r t k Run Nt K.
pose proof(goes_sound root start T d Ts p s l _ 0 _ _ _ _ At M E(YLY F s) (H _(YLY F s))r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;[destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &_&_&Q)];exact Q.
Qed.
End SiteContracts.
End QdXq.

Module QdXr.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdLJ QdOA.
Import finite_map alist.
Import QdO3 QdO5 QdOB QdLp Qae Qa5j.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import QdRH QdXi.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YFY vs)v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdRH.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- Yl04 _ _ _ _=>unfold Yl04;cbv beta iota end.
Ltac wstep::=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk::=repeat first[third|match goal with|- Ykrn _ _ _ _=>unfold Ykrn;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
inside(YgO w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykri _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Ykrm _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply Ykrh in R;pose proof(Ykrg _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykrp _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Ykrr in R;pose proof(Ykro _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yxx ->a<=h ->
(forall k,k<=h+Yyb*(Yxx+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyb*Yxx ->kn((strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=Yxx/\a0<=h+Yyb*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold Yxx;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
split;[apply Hx;unfold after,Yyb,Yxx,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold Yxx,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yxx)by lia.
assert(Ei:=Y6e i ltac:(unfold Yxx,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,Yxx,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyb,Yxx,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,Yxx,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyb,Yxx,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,Yxx,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyb,get_price,Yxx,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyb,Yxx,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*Yxx+account_rate*(YcP+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yxx ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (Y42 p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i p:word 64,l0=Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=Yxx/\
(p=p0 \/w2n p0<=w2n p<=YcP+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold Yxx;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdRH.count_table,list_table,Y42,Yr3;reduce.
assert(Gap:w2n p-w2n p0<=YcP+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*Yxx)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold Yxx,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yxx)by lia.
assert(Ei:=Y6e i ltac:(unfold Yxx,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YFY in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcP in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcP in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyb*(Yxx+1)+2*far_sort_cost+10*YXv.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,Yyb,Yxx,rows_cap,get_price,YXv,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgO w(t+n2w 24)%w)<=Yxx) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YJj[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdRH.count_table,list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[YJj guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgO ?v a=YgO w a,B:forall x,YgZ x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgO v(t+n2w 24)%w)<=Yxx)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y42,Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End QdXr.

Module QdXs.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdf Qzz QcC Qgb QdLp QdNy QdOC QdRH.
Local Definition sourceBase:N:=2701131776.
Import QdRI QdXh QdXq QdXi QdXr.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YJj s(Yh guestFn_bal_encode_account)en ->
YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QdXg.spec_ok YJj s(strlit "bal_encode_account")QdXr.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdXg.specs_ok YJj s count_table.
Proof. intros A;refine(QdXg.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdXg.YlFU _ _ _(QdRH.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab(YDJ 24)) ->
YbL s YJj few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le);rewrite Yl02 in Le.
destruct(YkPH F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdXq.goes_work YJj s count_table 150 YJj s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgO;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrr X en hp acc rows R out Q ->YCY X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->
YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->
Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->
YbL en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdGw.Yk7w in*;unfold QdGw.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Yks1.
apply Y0M;intros sr E1.
pose proof(QdGw.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdGw.one_shape _ _ _ E1)))as At1.
apply Y0M;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdGw.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6W _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y0M;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YVF X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsB;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7t X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdGw.Yk7v in*;apply Y0M;intros ar E5.
pose proof(QdGw.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdGw.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJQ,YtE;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YVF X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsB;[apply Yks0|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsB;[apply Yks0|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHx _ _ _ _ A6)as(c6&E6& ->);destruct(YHx _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6W _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YVF X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsB;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7u X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ykrz;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(Yl07 X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End QdXs.

Module QdXt.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdXn QdXo QdXk QdXf QdXh QdXj QdGv QdXp QdXs.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAi).
Hypothesis Rd:Yrr X s1 hp acc rows R out Q.
Hypothesis Wc:YCY X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk63 s1 R records).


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
Local Ltac put_with T:=seq ltac:(eapply(Yk6I s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgO:=eapply(Yk70 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6a].
Local Ltac u256_at:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7V s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7O;discriminate|eapply(Yk7X s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YciZ k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7H;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YlFg s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YlFd s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);inside.
Local Ltac vsq T:=eapply(YlFe s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Yk77;first[apply Yk6b|known]).
vb ltac:(vi)ltac:(eapply Yk7E;known).
vsq ltac:(eapply t_call;eapply Yk7J;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YlFh s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlFi s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6v;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yk6q).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(Yk6G s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(Yk6G s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi)ltac:(eapply Yk77;first[apply Yk7P|known]).
eapply(YlFf s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlFn s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6v;known).
bind_with ltac:(eapply(Yk7l X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk6v;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yk7l X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)YlFp account_mark YlFT eq_refl YWS);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yk5a X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End QdXt.

Module QdXu.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdXi.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcP+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcP+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcP+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=YcP+100/\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcP in*;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcP in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXu.

Module QdXv.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdXi QdXu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcP in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
*sums;unfold YcP in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcP+41)by(sums;unfold YcP in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXv.

Module QdXw.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdXi QdXu QdXv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1) ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcP in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcP in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdXw.

Module QdXx.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdXi QdXu QdXv QdXw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcP ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcP+9 ->
inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->
w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcP+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcP in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcP in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcP in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcP,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YkPM p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->QhI.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YkPM];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcP+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=YcP+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with
|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end
|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->w2n p+9<=w2n q<=YcP+50 ->
a<=7160000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcP+9|- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->w2n p+9<=w2n q<=YcP+50 ->
a<=7131000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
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
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdXx.

Module QdXy.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdXi QdXu QdXv QdXw QdXx.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->
a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOQ _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcP/\w2n st9+1<=w2n p<=YcP+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcP in*;lia);lia]);
assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdXy.

Module QdXz.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdLJ QdOA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Import QdOB QdXi QdXy QdXr QdXh QdXq QdXs QdOC.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdXg.spec_ok YJj s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdXq.body_ok YJj s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdXz.

Module QdY0.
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
Import Qc9 Qa4 Qg1 QU Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QLi QLp QdLp QdNy Qat QaE QJ Qc7 QaQ Qa5j Qfi QlS Qbb QaH Qas QaI QOA QaC Qib Qaw QY QdD4 QdD8 QdHW QdOB QdOC Qcc QdD5 QdGx Qcj QX9 Qad Qau Qbd.


Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbL:=(Qc9.YbL).
Import QdRI.
 
Import QdXt QdXz QdXs.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbL s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y0M _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbP caller bo arr pl rows n bs cell ->YkAm caller bs low arr ->
YbL(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(Ykre caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaF]) ->exists r,YaR caller bs row r/\YaB caller hq r/\forall b m,YZ r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk7y caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaF]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaF]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qas.Yx r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qas.Yx r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YP4 X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yjmp X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ Ykp4 YfK)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(Ykrf start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdIi.YkFI input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YJ):word 64).
assert(Lw:w2n low=w2n lg+YJ)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yae _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdY0.

Module QdY1.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdUD QdNd QdNY QdNc QdOc QdUE QMR QdUN QMZ.

Import QdXX QdXb QdXe QdY0.
Definition YlFq:=replaced union_phases AccessCheck YlFM.
Lemma YlFr:YJp YlFq.
Proof. exact(YCN _ _ _ union_phases_ok YlFP). Qed.
Definition YlFs:=replaced YlFq AccessList QdY0.few_list_literal.
Lemma YlFt:YJp YlFs.
Proof. exact(YCN _ _ _ YlFr QdY0.access_list_few). Qed.
Definition union_quote:=QcJ4.clock_quote(Yhx1(Yhuq YlFs)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YVt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl6C _ YlFt). Qed.
Print lowered_bound.


Eval vm_compute in(Yhuq YlFs,QdY0.few_list_literal).
End QdY1.

Module QdY2.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y2C cached.
Proof.
refine(YkXu refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YlFu:N:=Eval vm_compute in match Yl6G table_limit QMl.set_price(over cached)YUh with Some n=>n|None=>0 end.

Lemma YlFv:Yl6G table_limit QMl.set_price(over cached)YUh=Some YlFu/\dead_cost replay<=YlFu.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yl6G QMl.set_price over YUh YlFu cached.
Theorem YlFw:phase_ok StateRoot YlFu.
Proof.
refine(YbZ _ _ _(YaA _ _ Ykp5(YaA _ _ cached_prices_ok(YaA _ _ YkeO(funded_mpt _ Yl6H))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)(proj2 YlFv)).
- refine(funded_root_paid replay en table_limit QMl.set_price YUh(over cached)_(Counts en At _)_ _ _ _(proj1 YlFv)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(Yn _ _ _ _ _ _ At As)).
Qed.

Print YlFu.
End QdY2.

Module QdY3.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIV QyL Qnh Qlh Qij QcJ4 QcJ9 QdOd QdPE QdPH QdR2 QdPD QdRF QdRG QdRJ QdRj QdS6 QBZ QUS Qq1 QaX QJ QeM QeO Qfm QiJ.
Open Scope N_scope.

Import Qzl QdS7 QdSG QdSN QdST Qzq QdTD QZx Q2k QdTi QL5 QdUD QdNd QdNY QdNc QdOc QdUE QMR QdUN QMZ.

Import QdXX QdXb QdXe QdY0 QdY1 QdY2.
Definition YlFx:=replaced YlFs StateRoot YlFu.
Lemma YlFy:YJp YlFx.
Proof. exact(YCN _ _ _ YlFt YlFw). Qed.
Definition union_quote:=QcJ4.clock_quote(Yhx1(Yhuq YlFx)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YVt baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl6C _ YlFy). Qed.
Print lowered_bound.


Eval vm_compute in(Yhuq YlFx,YlFu).
End QdY3.

Module QdY4.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r.

 
Definition lean_rate:N:=300000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst QdMH.sharp_state) (snd QdMH.sharp_state)).
Local Abbreviation grown T p:=(grow lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n) ->YdY lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YfN(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YfN(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YfN(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YfN(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490318.


Lemma new_computed:YfN(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F QdMH.sharp_state).
{ unfold QdMH.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarT F)|constructor;[exact(QdMH.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdY lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygh _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygh _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygh _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygh _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdY4.

Module QdY5.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdY4.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Yb7 lean_rate root start run_body n ->
YdY lean_rate root start(YhX n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QK9.run_decl)). subst body.
exact(P s R M H).
Qed.

Lemma funded_check:YfN(Yl9[YhX pre_new]lean_rate YoL[84;85;240;245]YNG)YlC5=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem done_rate:YsJ Yie ->covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)lean_rate YlC5).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _ G(YaA _ _ YL2 done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(YlC3 YV s[YhX pre_new]lean_rate YoL[84;85;240;245]YNG YlC5
Gm(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _))
(Ygh _ _ funded_check)s t j(reached_root _ _)M Heap E W)).
Qed.
End QdY5.

Module QdY6.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E QdY4.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
List.Forall(YdY lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import QdY5 QWi QDj.
Definition split_rows price m:=YiW lean_rate(known m sharp_rows)Yg4 200 YUn(hot_rows++YlC2 lean_rate m[YhX price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY lean_rate root start)R ->
YFs lean_rate m R split_all=Some n ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok lean_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Ydo YoL in YFs lean_rate m(split_rows price m)split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:
YdY lean_rate root start(YhX price) ->
(let m:=Ydo gs in YFs lean_rate m(split_rows price m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold YlC2;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Import QdW7.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx lean_rate s YV price).
Theorem finished_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _ Given done_pairs_hold) (YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh witness_rate YV s(Qld.Ycq hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,done_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL pre_new done_flat(QdY5.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl6o _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End QdY6.

Module QdY7.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E QdY4.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
List.Forall(YdY lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 YUn(hot_rows++Ykks lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY lean_rate root start)R ->
YFs lean_rate m R split_all=Some n ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok lean_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Ydo YoL in YFs lean_rate m(split_rows m)split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Ydo gs in YFs lean_rate m(split_rows m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykku _ _ _ _ G)].
Qed.
Definition exit_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->YFT lean_rate YV revert_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _ Given(YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh witness_rate YV s(Qld.Ycq hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,mark_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL mark_flat mark_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(mark_select+5))eq_refl _).
refine(Yl6o _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End QdY7.

Module QdY8.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld QFC QdY6 Q3e.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)rate cheap) ->YFT rate YV terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV dear) ->
YFT rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear terminal YCM(YCM+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Split)(YaA _ _(YaA _ _(YaA _ _ Dear Done)YkkG)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D&Rounds) & ((Row&Fin) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YkkC 98 cheap dear terminal rate ltac:(lia)Pay(YklC input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)
Row Fin _ _ _ Fund).
intros s t q Me G;exact(YkkD s t q Me G).
Qed.

Import Q54 QFH QCH QEi QDj QdY4 QdY7 QdY5.
Definition low_total:N:=Eval vm_compute in ledger_total 98 YlC5 done_exit revert_exit YCM(YCM+98).
Theorem low_frames:YsJ Yie ->YFT lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 YlC5 done_exit revert_exit YCM(YCM+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear YL2 G)(finished_dear YL2 G));vm_compute;discriminate.
Qed.
End QdY8.

Module QdY9.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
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
Import QN QT Qc2 QG Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D QEM QkJ QbS Qat QQ QJ Qfp Qld.

Import QdMh QdN8 Qq1 Qrp QEA QY4 QZk QdNB QeM Qlh Qoq QbK QJ QK9 QcV QtV QdML QdMb QyV Qfm QeO QaX QxZ Qyj QBZ QCP QXb Q21.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Import QUS QNI Qrp QdY8 QdY4 QdWt QCH Qq1 QY4.
Lemma sign_check:YfN(Ykir lean_rate(YkeK YoL))Ykiz=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykir YkeK.
Theorem delegation_paid_lower:YklJ ->
covered_starts(fun _ _ s0 k=>Yb7 lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Ykiz).
Proof.
intros O;refine(YbZ _ _ _(YaA _ _ O YlE5));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YbV(Yh guestFn_set_delegation)s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(Ykix(Yh guestFn_set_delegation)s lean_rate(YkeK YoL)_ Ykiz(Ygh _ _ sign_check)s(reached_root _ _)).
exact(YkeN _ _ _(YLV(Yh guestFn_set_delegation)s YoL Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",Ykiz)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yja YqS)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yja YqS)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(YbV root start)YqS ->Yb7 lean_rate root start(Yh guestFn_run_frames)low_total ->
Yb7 lean_rate root start(Yh guestFn_set_delegation)Ykiz ->Yeh lean_rate root start(Ycq low_rows).
Proof.
intros G R D;refine(Ykie lean_rate root start[] (Yja YqS)chain_names(YHM root start YqS G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YHV lean_rate root start[(strlit "set_delegation",Ykiz)]_ _ _ _);[refine(YHV lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Yfvp as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:YjF YGy YFf ->YL7 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(YbV QG.entry_call start)YqS/\Yeh lean_rate QG.entry_call start(Ycq low_rows)).
Proof.
intros A C;pose proof(low_frames(Yklv(YklK YV _ _ A)C))as R.
pose proof(delegation_paid_lower(Yklw(YklK(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(YbZ _ _ _(YaA _ _(YkmD A C)(YaA _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(Ykm7 _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdY9.

Module QdYA.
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
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcvI QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS QcvF Qd6u Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QAk QdFi QdK Qik QdFj QCT QRr QLh.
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
Import Q9a QTl Q6O QNh Qc2t Q4B QlU Qcdr Qzk QUA Qcdv Qcdu QeW QXF QBP Q7z Qcu4 QUC Q9A.
Import Qbp QMD QTT QTo QbG QsI QdC QCR QNS QCy QaA Qko QcGu QcGn QEb QFP QaO QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QGJ Q26 Q5I Qu2 QSr Q3R Qa3 ProtectedGlobal QdJ Qau Q27 QbR Q33 QgK Qbh Qb2 QT QQK Qag Qs7 Q3S Qpl Q5Y Q4V QaN Qmo Qn1 Qav Qaw Qam QB4 Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L Qc5 Q9d Quw Qb2d Qgx QWP Qcc Qa7 QcDz QcEJ Q8o QSM Qah QeE Qa9 Qc1 QcEL QcEM QnS Qca QcEN Qxr Qbv QeJ QCM QCA Qfe Qdq Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QcEO Qb2s QcFR QpR QcF6 QcFI QLK QmP Qb0 QcFO QIb QcFf QcFh QcFg QOD Qv7 QQE QSz QqU QDu QcGw QcGx QIW Qug Qv9 QcGy QPo Qh4 QR7 QbI Qco Qb36 QcFc QcFi QcH2 QcH3 QbO QQs Q7f QNU QiW QcFo QcFq QzG QbXC Qaw1 QdN QSl QHa QRk QSE Qfx QcFr QcFt QcFu QbX6 QcFM Qb5y QgG QrZ QbX9 Qao QaF QaC QbXB QcEQ QoG QcFK QcFJ QRF QjY QcF3 QcFL QMx QUV Qdw Q6V Qvb QEV QmK Qea Qdb Qay Qbo QeD Qauv Qtc QcW Qeb Qno Qav7 QiL QoK Qd2 Qwm QfZ Qgm QiM Qa5 QCQ QaI Qfi Qgj Qc6 Qf3 Qcr Qoh Qak Qgo QfD Qg5 QgX Qeq QcG Qe0 Qfh QcU Qdu QaS Qdx QcY Qby Qf2 QbE QbH QfC Qa1 Qfs Qf1 QeB Qbx QbN QcT Qey QbQ Qdp Qbl QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QhG Qho Qg3 QgR QgU QhJ Qhk Qgt QhW QhO Qhc QhS Qg9 QhU QhX QhM QeQ Qfr QhK Qev QeR Qes QFL Qfj QhZ QbIh QcFs QcEB QbWn Qd0 QhQ QbX7 QcH Qrm Qwt QIM QH8 Q22 QLG QbL QcEU QcEV QcFd QcH4 QcEF QcEt QcE8 QcFN QcFP QcFQ QCl QaXN QbWq Qhm Q6s Q71 Q8y Q2N QcFH QbWy QbWz QbWo QNK QFN QbX4 Qcz QcFF Qiq QfM Qbf QcFb QcFS QoO Qbu QcH5 QcFe QF7 QaE Qat Qb5z QZQ Qa4 QNH Qb1J.
Import QcH7 QcFZ Qax QPB Qkd QaY QaT QbC Qpp QxN Qlr QYb Qbk Qdi Qb1I QAV QEH QbX5 Q0b QbX0 Q0F QZm QGR Qb0b Qkx QeM QeO Qfm QiJ QBx QRY QNy QYM Qb2C Qb29 QvD QAk QdFi Qd7c Qde Qcn Qcf QdFj QWh QfO Qai QaM QdL6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa QsD QdL7 QdLm QdLn QdLl QdMi QdN7 QUS Q4v QvA QaP Qfp Qld QdMh QdN8 Qq1 Qrp QEA Qlh Qoq QdNI QdNL QdNR Qam Qb0 QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdNX Qcz Qav Qde Qax.
 

Import QdY9 QdXR QdNY QdNd QdNc QsZ QXQ QdOb QdOR QdMf QdUC QdXS QJ0 QdY4.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YsD sys ->Yb7 lean_rate YsD sys YcSl QdXS.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(YbZ _ _ _ QdXS.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YME witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdXS.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yja system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yja system_list)system_rows YsD with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yja system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YUA(row_price[] (Yja system_list)system_rows YsD)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yja YqS low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(YbV QG.entry_call start)YqS ->Yeh lean_rate QG.entry_call start(Ycq low_rows) ->
(forall sys,reached QG.entry_call start YsD sys ->Yb2 YsD sys merge_program Ykms) ->
(forall sys,reached QG.entry_call start YsD sys ->Yb7 lean_rate YsD sys YcSl QdXS.system_builder_literal) ->
Yb7 lean_rate QG.entry_call start YsD system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(YbV YsD x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykns(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(Yknw _ _ _ _ Rx a). }
pose proof(YHM YsD x system_list Gl)as E.
assert(Seed:Yeh lean_rate YsD x(Ycq system_seed))by exact(Yko1 _ _ _ _ _ _ _ Yknt(Builder x Rx) (Ykny _ _ _ _ Rx _ _ Rows)).
pose proof(Ykie lean_rate YsD x[] (Yja system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Ykid lean_rate YsD x[] (Yja system_list)system_rows YsD system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:YjF YGy YFf ->YL7 ->Yko5 ->precise_builder ->YFT lean_rate YsD system_flat.
Proof.
intros G Bl M B;refine(YbZ _ _ _(YaA _ _(low_lists G Bl)(YaA _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in YkoW(YkoT system_flat).
Definition tail_small:N:=Eval vm_compute in YkoW(YkoS checked_small).
Lemma small_computed:YUA(YkoT system_flat)checked_small=true/\YUA(YkoS checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdUC.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdUC.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:YjF YGy YFf ->YL7 ->Yko5 ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:YjF YGy YFf ->YL7 ->Yko5 ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkgQ _ _ _ _ _ Sys u r z j At Mu(Yko6 _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlEp _ u M B U P At));lia.
Qed.
End QdYA.

Module QdYB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg.
Local Opaque Yi guestAst.


Import Qit Qayd Qy7 QD1.
Local Opaque evaluate.
Lemma byte_tail {F} i n b:Ya0Y i n 1 b ->
forall(s:state 64 F)x z,Ya s i x ->Ya s n z ->
clock s<=w2n z-w2n x+clock(snd(evaluate(While(chunk_guard i n 1 false)b,s))).
Proof.
intros(Delta&Keep&Zero&Stores)s x z.
remember(w2n z-w2n x)as j eqn:J;revert s x J.
induction j as[j IH]using(well_founded_induction N.lt_wf_0).
intros s x ->X Z;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold chunk_guard at 1;cbn[eval];rewrite X,Z;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n x)(w2n z))as[More|Done].
2:change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(YoX i b 1 Delta(dec_clock s)_ X)as D.
pose proof(YoX n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YDQ _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[YuV]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(Ya0T _ _ _ Stores E).
- cbn[YuV]in D,K;rewrite(proj1 WORD_ADD_0)in K.
assert(Step:w2n(x+n2w 1)%w=w2n x+1).
{ rewrite<- (n2w_w2n x)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt z);lia]. }
specialize(IH(w2n z-w2n(x+n2w 1)%w)ltac:(rewrite Step;lia)t _ eq_refl D K).
cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma YlFz {F} i n(s:state 64 F):
eval s(chunk_guard i n 8 true)=Some(ValWord(n2w 0)) ->
exists x z,Ya s i x/\Ya s n z/\ w2n z-w2n x<=7.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybd s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 8)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
rewrite<-(n2w_w2n x),word_add_n2w,w2n_n2w in L.
pose proof(N.Div0.mod_le(w2n x+8) (dimword 64));lia.
Qed.
Lemma branches {F} g p q a b c(s:state 64 F):
clock s<=a+clock(snd(evaluate(p,s))) ->
(forall t,evaluate(p,s)=(None,t)->clock t<=b+clock(snd(evaluate(q,t)))) ->
clock s<=c+clock(snd(evaluate(q,s))) ->
clock s<=N.max(a+b)c+clock(snd(evaluate(Seq(If g p panLang.Skip)q,s))).
Proof.
intros A B C;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _).
- destruct(evaluate(p,s))as[[r|]t]eqn:E;cbn[snd]in A|-*;[lia|specialize(B t eq_refl);lia].
- rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];lia.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yjo 32+Yjo 8)+(0+(7+0)))(Yjo 8+(7+0)).
Theorem thin_budget {F} d:Ya2K d ->Ya0e d ->
@Ya2H F(Yh d)thin_ticks.
Proof.
unfold Ya2K,Ya0e. destruct(Y3E d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_&_&W&B&L)s D. unfold Y3X.
apply Ya19 with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yjo 32+Yjo 8)+(0+(7+0)))(Yjo 8+(7+0))).
unfold scan_suffix;apply branches.
- apply Ya2I;[exact(scan_window _ _ _ wide ltac:(lia))|exact(scan_window _ _ _ medium ltac:(lia))|exact D].
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YPM;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlFz _ _ _ Off)as(x&z&X&Z&Few);apply YPM;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YDQ(panLang.Return _)0 eq_refl a). }
- apply YPM;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all:intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];
destruct(YlFz _ _ _ Off)as(x&z&X&Z&Few);
apply YPM;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];
intros a _;exact(YDQ(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End QdYB.

Module QdYC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg.
Local Opaque Yi guestAst.


Import Qit Qayd Qy7 QD1.
Local Opaque evaluate.
Import QdYB.
 
Lemma YlG0 {F} i n b:Ya0Y i n 8 b ->
forall j(s:state 64 F)x z,Ya s i x ->Ya s n z ->
w2n z<w2n(x+n2w(8+8*N.of_nat j))%w ->
clock s<=N.of_nat j+clock(snd(evaluate(chunk i n 8 b,s))).
Proof.
intros(Delta&Keep&Zero&Stores)j.
induction j as[|j IH];intros s x z X Z Bound;unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;
unfold chunk_guard at 1;cbn[eval];rewrite(Ybd s i _ _ X),Z;cbn[ValWord word_cmp];unfold word_hs;
change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 8)%w));rewrite word_lo_w2n;
destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[Done|More];cbn[negb];
try solve[change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia].
- change(w2n z<w2n(x+n2w 8)%w)in Bound;exfalso;exact(N.lt_irrefl _(N.lt_le_trans _ _ _ Bound More)).
- change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(YoX i b 8 Delta(dec_clock s)_ X)as D.
pose proof(YoX n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YDQ _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
+destruct r;cbn[YuV]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(Ya0T _ _ _ Stores E).
+cbn[YuV]in D,K;rewrite(proj1 WORD_ADD_0)in K.
specialize(IH t _ _ D K).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in IH.
replace(8+(8+8*N.of_nat j))with(8+8*N.of_nat(Datatypes.S j))in IH by lia.
specialize(IH Bound);unfold chunk in IH;cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma YlG1 {F} i n(s:state 64 F):
eval s(chunk_guard i n 32 true)=Some(ValWord(n2w 0)) ->
exists x z,Ya s i x/\Ya s n z/\ w2n z<w2n(x+n2w 32)%w.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybd s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 32)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 32)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
exact L.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yjo 32+3)+(0+(7+0)))(Yjo 8+(7+0)).
Theorem thin_budget {F} d:Ya2K d ->Ya0e d ->
@Ya2H F(Yh d)thin_ticks.
Proof.
unfold Ya2K,Ya0e. destruct(Y3E d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_&Wide&W&B&L)s D. unfold Y3X.
apply Ya19 with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yjo 32+3)+(0+(7+0)))(Yjo 8+(7+0))).
unfold scan_suffix;apply branches.
- apply YPM;[apply scan_window with(d:=32);[exact wide|lia|exact D]|].
intros t E;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 Wide))))E)as[_ Stop].
destruct(YlG1 _ _ _ Stop)as(x&z&X&Z&Off).
exact(YlG0 _ _ _ W 3%nat t x z X Z Off).
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YPM;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlFz _ _ _ Off)as(x&z&X&Z&Few);apply YPM;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YDQ(panLang.Return _)0 eq_refl a). }
- apply YPM;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all:intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];
destruct(YlFz _ _ _ Off)as(x&z&X&Z&Few);
apply YPM;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];
intros a _;exact(YDQ(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End QdYC.

Module QdYD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg.
Local Opaque Yi guestAst.


Import Qit Qayd Qy7 QD1.
Local Opaque evaluate.
Import Qa4 Qnn QaE Qc2 QdYC QbW Qat QQ QwV QK9.
Definition copy:=Eval vm_compute in 38+96*thin_ticks.
Definition zero:=Eval vm_compute in 36+65*thin_ticks.
Lemma YkRu F:@YNL F(fact "memcpy" copy).
Proof.
refine(QwV.named "memcpy" (Yh guestFn_memcpy)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaEC YI _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(thin_budget _(proj1 checked_memory_routines) (proj1 actual_scans)s D).
change copy with(38+96*thin_ticks);lia.
Qed.
Lemma zero_bound F:@YNL F(fact "memzero" zero).
Proof.
refine(QwV.named "memzero" (Yh guestFn_memzero)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaEC YI _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(thin_budget _(proj2 checked_memory_routines) (proj2 actual_scans)s D).
change zero with(36+65*thin_ticks);lia.
Qed.
Print copy.
Print zero.
End QdYD.

Module QdYE.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

 
Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price final
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>final end) /\
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m
|_=>0<n end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=final+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as[bound next].
destruct(YaN charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End QdYE.

Module QdYF.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qit QbS QaBB QjO Qbf QaP.
Lemma YlG2 {F} (s:state 64 F)e v:
eval s(LoadByte e)=Some v ->exists x:word 8,v=ValWord(w2w x).
Proof.
cbn[eval];destruct(eval s e)as[[[w]|ps|nm ps]|];try discriminate.
destruct(mem_load_byte _ _ _ _)as[x|];try discriminate;intros[= <-];exists x;reflexivity.
Qed.
Lemma YlG3 {F} (s t:state 64 F):
evaluate(YFX,s)=(None,t) ->eval s Ya5G=Some(ValWord(n2w 0)).
Proof.
intro E;pose proof E as D;rewrite diff_structure in D.
destruct(YdU _ _ _ _ _ _ D)as(v&u&V&_).
assert(P:exists x y:word 8,v=ValWord(n2w(N.lxor(w2n x)(w2n y)))).
{ unfold Ya5G,probe in V;cbn[extra.OPT_MMAP eval]in V.

destruct(eval s(LoadByte Ya4w))as[a|]eqn:A;[|cbn[eval]in A;rewrite A in V;discriminate V].
destruct(eval s(LoadByte(Op Add[local_arg "b";local_arg "i"])))as[b|]eqn:B;[|cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V;discriminate V].
assert(R:eval s(LoadByte Ya4w)=Some a)by exact A.
cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V.
destruct(YlG2 _ _ _ R)as[x ->];destruct(YlG2 s(Op Add[local_arg "b";local_arg "i"])b B)as[y ->].
exists x,y;change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some v)in V;injection V as<-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
destruct P as(x&y& ->);destruct(decide(x=y))as[->|Ne];[now rewrite N.lxor_nilpotent in V|].
exfalso;exact(YbXw _ _ _(YbXz _ _ Ne)V E).
Qed.
Lemma YlG4 {F}(s t:state 64 F)j:
evaluate(YFX,s)=(None,t) ->source_work YI YFX s=Some j ->j<=22.
Proof.
intros E J;rewrite Qc7.Ybb,diff_structure in J;cbn[work_layer]in J.
rewrite(YlG3 _ _ E)in J.
set(mid:=set_var(strlit "x") (ValWord(n2w 0))s)in*.
assert(Skip:evaluate(If branch_guard Ya5H panLang.Skip,mid)=(None,mid)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(evaluate(panLang.Skip,mid)=(None,mid));rewrite evaluate_eqn;reflexivity. }
unfold mid,set_var in Skip;rewrite Skip in J.
cbn[work_layer]in J.
assert(G:eval mid branch_guard=Some(ValWord(n2w 0)))by reflexivity.
unfold mid,set_var in G;rewrite G in J.
rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[negb work_layer Ya5I]in J;injection J as<-;vm_compute;discriminate.
Qed.
End QdYF.

Module QdYG.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qit QbS QdYE QdYF.
 
Definition YlG5:=1+Yjo 1.
Theorem YlG6 {F}:@Ycm F YI(Yh guestFn_htab_first_diff) (236+26*YlG5).
Proof.
intros s r t k M E Ok Work.
replace(236+26*YlG5)with(2+(234+26*YlG5))by lia.
eapply(YqP(strlit "i")One(Const(n2w 0))_ s t r k(234+26*YlG5));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as<-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
replace(234+26*YlG5)with(1+((229+26*YlG5)+4))by lia.
refine((YsB st(While Y9g YFX) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (229+26*YlG5)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(rank:=fun p:state 64 F=>1+Ya51 p 1).
assert(B:total<=229+26*rank st).
{ refine(ranked_last_work YI Y9g YFX(fun p n=>mapped p/\ n=rank p)22 225 _(rank st)st res fin(conj M eq_refl)Loop Nt total W).
intros p n v out mid(Map& ->)Guard Nz Cl Body GoodBody.
split.
*intros j J;pose proof(YaJy _ 8 _(eq_refl:YaJx YFX 8=Some 225) (Ya4P _ _ Ya5N) (dec_clock p)_ _ _ Map Body GoodBody J)as Exp.
destruct out as[oo|];[destruct oo|];try exact Exp.
all:destruct(Ya5O(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[Nor _];try discriminate;exact(YlG4 _ _ _ Body J).
*destruct out as[oo|];[destruct oo|];try solve[unfold rank;lia].
all:destruct(Ya5O(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[_ Less];
exists(rank mid);split;[unfold rank;apply N.add_lt_mono_l;exact Less|split;[exact(YQ _ _ _ _ Body Map)|reflexivity]].
}
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,YlG5;apply N.add_le_mono_l;unfold Ya51,Yjo.
destruct(eval st Ya4w)as[[[w]|xs|nm xs]|];try lia. unfold Ywk;rewrite !N.div_1_r;lia.
- intros mid _ res fin val _ _ Ret;rewrite Qc7.Ybb in Ret;now injection Ret as<-.
Qed.
End QdYG.

Module QdYH.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdLO Qzh QdYD QdYG.
Definition setters:=List.fold_left YkRa(List.map strlit["htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"])
(header_table|+ (strlit "memcpy",QdYD.copy) |+ (strlit "htab_first_diff",236+26*YlG5)).
Lemma YlG7 F:@Yds F(YaX setters).
Proof.
assert(C:YlI(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yh guestFn_memcpy)One)by look_up.
assert(D:YlI(strlit "htab_first_diff") [(strlit "a",One);(strlit "b",One);(strlit "key_len",One)] (Yh guestFn_htab_first_diff)One)by look_up.
unfold setters;apply YkRe.
exact(YmM _ _ _ _ _ _(YmM _ _ _ _ _ _(YkTt F)C(YkRu F _ _ _ C))D YlG6).
Qed.
Definition YlG8:=normal_quote_using YkRD(YaX setters) (Yh guestFn_htab_set).
Definition YlG9:=Eval vm_compute in match YlG8 with Some v=>v|None=>0 end.
Print YlG9.
Lemma YlGA F:@Ycm F YI(Yh guestFn_htab_set)YlG9.
Proof.
refine(YBe _ _(YlG7 F)_ _ YkRE _).
vm_compute;reflexivity.
Qed.
End QdYH.

Module QdYI.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 

Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QdYH.YlG9);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match YdJ(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:YdJ(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*YbE.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbE.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yi(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yi(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(Ykfn++Ykfl)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Yds F(listed restore_list).
Proof.
unfold restore_list;refine(Ykfp _ _ _ _ _ _ _ set_declared(QdYH.YlGA F)).
refine(Ykfp _ _ _ _ _ _ _ del_declared(YLt _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed YdJ YkRI YaX.
Theorem set_loop_bound {F} (s t:state 64 F)r k:
mapped s ->evaluate(YFB,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YFB s=Some k ->k<=4+(4+restore_pass)*YDI s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body
(fun st n=>mapped st/\n=YDI st)restore_pass _(YDI s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Ye6 _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YDI st).
{ destruct(YapJ st v Guard Nz)as(snap&len&S&L&Less);unfold YDI,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yio journal_body eq_refl(dec_clock st)u _ Run).
+exists(YDI u);split;[exact(YapK(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:
mapped s ->evaluate(Yh guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YDI s.
Proof.
intros M E Good W;change(evaluate(Seq YFB(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFB(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W;destruct(evaluate(YFB,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YDI s);lia.
- rewrite<-Ybb in W;destruct(YaN YI YFB s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YDI s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbE ->YDI s<=YbE.
Proof. intros N Le;unfold YDI;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
Yb2 QG.entry_call start(Yh guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(Yebb before initial Decl)as(Count&Cap).
destruct(YebW start(proj1 M)Count)with(p:=Yh guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfJ0 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfIs start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:YjF(Yh guestFn_state_restore)capped_restore_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.

Print capped_restore_price.
End QdYI.

Module QdYJ.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import QXb.

Import QdMa.
Definition YlGB:=(strlit "htab_set",QdYH.YlG9)::(Ykfn++Ykfl).
Lemma YlGC {F}:@Yds F(listed YlGB).
Proof.
unfold YlGB;refine(Ykfp _ _ _ _ _ _ _ QdYI.set_declared(QdYH.YlGA F)).
exact YLt.
Qed.
Definition union_step:N:=Eval vm_compute in match YdJ(listed YlGB)Ykha with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:YdJ(listed YlGB)Ykha=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YlGD:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YlGD.
Theorem counted_union_work {F}(s:state 64 F)src count n:
mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykha).
assert(Exact:Qc9.YbL s YyF(union_counted(YF6 count))).
{ set(work:=YI loop+(YI loop+union_step)*YF6 count).
replace(union_counted(YF6 count))with(declaration_work YyF(1+(work+2)))
by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YF6 count+2)))=14+(4+union_step)*YF6 count);lia).
apply(YVP YyF s(1+(work+2)));intros cap A.
pose proof(YsZ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGU loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye6 F _ YLt(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykha count union_step eq_refl eq_refl eq_refl(@Ye6 F _ YlGC _ _ union_step_checked)M);
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykhj count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
End QdYJ.

Module QdYK.

Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI Qdl QcK QdUq QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBC.
Theorem scan_credit {F} root(start s:state 64 F)count rate:
YlAI root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->
Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->
Yfx rate s union_scan(QdYJ.union_step+4+60798*YF6 count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBC).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\
exists i,Ya st index_key i/\ fuel=Ye5 count-Ye5 i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 QdYJ.union_step _ _ _(YF6 count)s A M H _).
- apply YzW;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye6 F _ QdYJ.YlGC _ _ QdYJ.union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(Yio body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye5 i<Ye5 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yio body Falls _ _ _ B)|].
pose proof(YhS index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQ7 i 1(Ye5 count)Lt ltac:(rewrite N.add_0_r;unfold Ye5;apply N.mod_lt;discriminate))as Step.
exists(Ye5 count-Ye5(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybk bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdYK.

Module QdYL.

Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaZ Qak QY QpO Qll Qay QhR Qa1 Qdt QaK QaG QQ Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaE3 QdY QaP Qa0 Qds Qb9j QaD Qih QdT QOI QFI.
Import Parameters.

Import Qdb QdUi QdUh Qmy Qas Qdz Qgk Qfp Qc7 Qat QaE QJ.
Open Scope N_scope.
Import QdUj QbS QwI Qdl QcK QdUq QdUn QdMa QXb QbW QtG Qc9.
Import lemmas.

Import QdYK QxH Qa0Y Qae.
Definition union_allowance n:=QdYJ.union_step+14+60798*n+12*(1+w2n Yz).
Theorem union_credit_work {F}(s:state 64 F)src count n:
mapped s ->has_heap s ->YlAI YyF s ->
Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=QdYJ.union_step+4+60798*n+12*(1+w2n Yz)).
replace(union_allowance n)with(declaration_work YyF(1+(work+2)))
by(unfold union_allowance;change(5+(2+(1+(work+2)))=QdYJ.union_step+14+60798*n+12*(1+w2n Yz));unfold work;lia).
apply(YVP YyF s(1+(work+2)));intros cap A.
pose proof(YsZ _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGU union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye6 F _ YLt(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YyF s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yfx 12 entry union_scan(QdYJ.union_step+4+60798*YF6 count)).
{ apply(scan_credit YyF s entry count 12 P At M H ltac:(lia));
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(Ykhj count n Le Small).
destruct H as(low&Floor);pose proof(YkgN low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QVD QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN Qaw8 Qaw9 QaI QAS QOI QlO Qax Qmy QaMa Qd3T Qap Qih Qck QFJ QdT.

Import QdUs.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:
mapped initial ->reached QG.entry_call initial YyF s ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src rows ->Yau src=Yau dst ->
(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YaB s hp dst ->YcY s hp owns(dst::rows) ->
Yj s(Yx src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qc9.YbL s YyF(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yx src)count n(path_mapped _ _ _ _ M R)_
(YlAV initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdYL.

Module QdYM.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QoX Qel QdNJ QbE7 QawQ QawP Qb8q Qc53 Qc54 Qb8w Qb8t Qb8u Qb8s Qvw QoK QawM QdZ QlO Qasc Quf Q21 QXb QdNI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation YBO:=(Yh guestFn_htab_union_into).
Import Qa2 Qaa Qao QdYL QdNK Qc9.

Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:
mapped initial ->reached QG.entry_call initial YBO(set_locals ls(dec_clock s)) ->
code s=Yi ->Yhz s hp owns bs ts arr old others ->
List.In off YYP ->YN(YAc off)(strlit "htab_union_into")args ->
QJ.entry_call s(strlit "htab_union_into")args YBO ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))YBO(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(YkmY off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybl s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YcPX s _ bs off(Yx dst)Bs(conj Dd Sd)),(YcPX s _ ts off(Yx src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yl en=Yl s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yx dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yx src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcY en hp owns(dst::rows)).
{ apply(YU9 s en hp owns _ Fen);exact(YeZ5 s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }

destruct(YkmH s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->
Ya en(strlit "src")(Yx src) ->Ya en(strlit "dst")(Yx dst) ->
List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->
Yhz s hp owns bs ts arr old(o1++dst::o2) ->
Yj en(Yx src)24=panSem.Word n ->w2n n<=inner_limit ->
Qc9.YbL en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:YcY en hp owns(dst::rows)).
{ apply(YU9 s en hp owns _ Fen);exact(YeZ5 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhz x hp owns bs ts arr old others ->
YkmW q=true ->lreach merge_program x q c ->
(exists off,List.In off YYP/\q=YAc off/\
forall args ls rt,YN q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YBO ls rt ->
reached QG.entry_call initial YBO(set_locals ls(dec_clock c)) ->
Qc9.YbL(set_locals ls(dec_clock c))YBO(union_allowance inner_limit)) \/
exists y,reached merge_program x YvK y/\Ykma owns bs ts arr others y/\lreach YvK y q c.
Proof.
intros M At T N L.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L)))as Cc.
change merge_program with(Yh guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(YkmX(Ykma owns bs ts arr others)initial(Ykmb initial owns bs ts arr others M)YvK YYP x q c
(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdYM.

Module QdYN.
Import QXl QaZ Qaw Qag Qbg QfI Qbf Qxd Qds Qbw Qay QaV QaZW QKg Qdb QaY QrM QaK QAE QH3 Qth QarH Qck QaT QcP QaCw Qah QrR QbBQ QbE.



Import Qc2 Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf QbS QhA Qo8 Quc.
Import Qzh QSZ QdM4 QkU QbBR Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qbo QaH QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq Qad Qaf Qaa QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Qa2 QeA QawN QawQ QawP Qej QawR QawH Qfi QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Q6G Qmn Qnq Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl QvD Qny Qxc Qyt Qro Qzg QfN QwG Qet QAw QVT QbB QrS Qjf Qie Qae QJA Qyy QRq Qbe Qjj QlB QbY Qap QkG QaX QaL Qa4 QdNF QsT Qdj Qcp Qw2 QtN QiH Qacw QCF QzD QXb.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
 
Import QuO QI5 Qvx Qa5g Qas8 Qa5j QGz QXb QsD Qa3L.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 Qjn QfV QjO Qak Qdh QX9 Qb62 Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.

Import QoX Qel QdNJ QbE7 QawQ QawP Qb8q Qc53 Qc54 Qb8w Qb8t Qb8u Qb8s Qvw QoK QawM QdZ QlO Qasc Quf Q21 QXb QdNI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8p QY Qb8v QF2 Quz QbD Q3f Qvy QdNK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBO:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdYL QdYM.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
Yf4h owns bs ts arr o b key src(Yl u2) ->evaluate(miss_arm,u2)=(None,w2) ->
forall locals2 dw,mapped initial ->
reached QG.entry_call initial YBO(set_locals locals2(dec_clock w2)) ->
FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->
FLOOKUP locals2(strlit "src")=Some(ValWord src) ->
Qc9.YbL(set_locals locals2(dec_clock w2))YBO(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YVB,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(Yf4k x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf50 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcA x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YB in Cw;lia. }
destruct(Y0C x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybe x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YQ _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeIU in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(Yf4z w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YHY x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YHY w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhc w1(Yx rb)(n2w 20*n2w 8)%w Q).
{ apply(YUR w1 _ _ P Q);[|apply(Y5I x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysf x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YhY w1(Yx qt)key)by(apply(YeIR x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCB w1 rb)by exact(YXz x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf4y w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).


intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++YdA rb new::post).
assert(ReadyD:YaB fs stop dst).
{ apply(Ysf w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(YkmH fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdYN.

Module QdYO.
Import QXl QaZ Qaw Qag Qbg QfI Qbf Qxd Qds Qbw Qay QaV QaZW QKg Qdb QaY QrM QaK QAE QH3 Qth QarH Qck QaT QcP QaCw Qah QrR QbBQ QbE.



Import Qc2 Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf QbS QhA Qo8 Quc.
Import Qzh QSZ QdM4 QkU QbBR Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qbo QaH QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq Qad Qaf Qaa QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Qa2 QeA QawN QawQ QawP Qej QawR QawH Qfi QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Q6G Qmn Qnq Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl QvD Qny Qxc Qyt Qro Qzg QfN QwG Qet QAw QVT QbB QrS Qjf Qie Qae QJA Qyy QRq Qbe Qjj QlB QbY Qap QkG QaX QaL Qa4 QdNF QsT Qdj Qcp Qw2 QtN QiH Qacw QCF QzD QXb.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
 
Import QuO QI5 Qvx Qa5g Qas8 Qa5j QGz QXb QsD Qa3L.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 Qjn QfV QjO Qak Qdh QX9 Qb62 Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.

Import QoX Qel QdNJ QbE7 QawQ QawP Qb8q Qc53 Qc54 Qb8w Qb8t Qb8u Qb8s Qvw QoK QawM QdZ QlO Qasc Quf Q21 QXb QdNI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8p QY Qb8v QF2 Quz QbD Q3f Qvy QdNK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBO:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdYL QdYM QbL QdYN QdNL.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YPS owns bs ts arr o b(Yl s) ->
lreach YWk s site c ->YN site(strlit "htab_union_into")args ->
QJ.entry_call c(strlit "htab_union_into")args YBO ls rt ->
mapped initial ->reached QG.entry_call initial YBO(set_locals ls(dec_clock c)) ->
Qc9.YbL(set_locals ls(dec_clock c))YBO(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YWk in At.
destruct(Qel.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeIj s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeIl _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yl u0=Yl en)
by exact(YB9(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qb8r.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf4k x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf4j x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf4i x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Y7n en ow Src)by exact(Yf4S x0 en ow Src Dm Mm Iv).
destruct(Yf4d en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)
as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeIh eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))
by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf4h owns bs ts arr o b key src(Yl u)).
{ destruct(Yf4k en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf4l en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YKD in Reach.
destruct(Qel.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf4n u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yl g0=Yl eg)by exact(Yyj eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YH2 m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold YeIc in Rest.
destruct(Qel.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YQ _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yl z2=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y47 by congruence;rewrite Y47 by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y47 by discriminate;rewrite Yf4r;reflexivity. }
clearbody z2.
destruct(Qel.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(Ykml _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(Qel.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YQ _ _ _ _ Br M2)as Mw.
destruct(Yf4o w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybk(strlit "s")(If YOM miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.

intros Mi Ren.
change(evaluate(If YOM miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YOM=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YOM;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(YcX _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf4r in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YHY x0 h others v/\~Src v/\v<>Yx q1)in Ov.
destruct(Y0C x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:Ysv x0 bw P).
{ pose proof(Yf4e x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:Ysv eg bw P)by(apply(Yf4p x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YLz eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YND eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(YkmH x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite<-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in*end.
assert(Fx0:Yl en2=Yl x0)by(change(Yl z2=Yl x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+unfold Ya;rewrite Aqs;exact Lsrc.
+unfold Ya;rewrite Aq2;exact Ld.
+change(Yj(Yl en2) (Yx qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdYO.

Module QdYP.
Import QXl QaZ Qaw Qag Qbg QfI Qbf Qxd Qds Qbw Qay QaV QaZW QKg Qdb QaY QrM QaK QAE QH3 Qth QarH Qck QaT QcP QaCw Qah QrR QbBQ QbE.



Import Qc2 Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf QbS QhA Qo8 Quc.
Import Qzh QSZ QdM4 QkU QbBR Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qbo QaH QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq Qad Qaf Qaa QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Qa2 QeA QawN QawQ QawP Qej QawR QawH Qfi QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Q6G Qmn Qnq Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl QvD Qny Qxc Qyt Qro Qzg QfN QwG Qet QAw QVT QbB QrS Qjf Qie Qae QJA Qyy QRq Qbe Qjj QlB QbY Qap QkG QaX QaL Qa4 QdNF QsT Qdj Qcp Qw2 QtN QiH Qacw QCF QzD QXb.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QY Qxd Qds Qbw Qac Qay QaV QaZW Qbo QKg QaN Qdb QaB QaY QrM QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QaCw Qah QrR QbBQ Qab QbE.



Import QN QT Qc2 QJ Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMY Qfm Qoq Qlh QnU Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
 
Import QuO QI5 Qvx Qa5g Qas8 Qa5j QGz QXb QsD Qa3L.

Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 Qjn QfV QjO Qak Qdh QX9 Qb62 Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.

Import QoX Qel QdNJ QbE7 QawQ QawP Qb8q Qc53 Qc54 Qb8w Qb8t Qb8u Qb8s Qvw QoK QawM QdZ QlO Qasc Quf Q21 QXb QdNI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8p QY Qb8v QF2 Quz QbD Q3f Qvy QdNK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation YBO:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import QdYL QdYM QdYO QdNL.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhz x hp owns bs ts arr old others ->YSn x hp old others Src bs ts bw ow ->
Yb2 merge_program x YBO(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YP _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(Yn _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(YkmR x YBO u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(YkmV x u L)|].
assert(Ns:YkmW site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(Ykmp initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(YAc off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(YkmJ _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Ykmo y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb8v.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(Yn _ _ _ _ _ _ Ry(Yn _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|
exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yi)by exact(YP _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 Ykmq)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YPS owns bs ts arr o b(Yl st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->
reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->
evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Yvb _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhWC merge_program x owns bs ts arr o b Cx
(fun u v r' flag key src Ru=>Yf4u initial owns bs ts arr _ _ M(Qb8u.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(Yn _ _ _ _ _ _ At Ru))
(dec_clock a)z r(Yn _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf4Y e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf4Y e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(YkmF _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(Yn _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf4Y e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf4Y e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdYP.

Module QdYQ.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(Ykfn++Ykfl)).
Import QuO QI5 Qvx Qa5g Qas8 Qa5j QGz QXb QsD Qa3L.
Open Scope N_scope.
Import QdNI.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).

 
Definition merge_callee(x:N)(f:mlstring):option N:=
if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 6349299548827 else None.

Definition merge_step:N:=7605162226600.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->f<>strlit "htab_set" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N S;destruct(decide _)as[E|_];[contradiction|].
do 3(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]).
destruct(decide _)as[E|_];[contradiction|discriminate].
Qed.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:Yb2 merge_program s YyF n ->@YiY F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YyF).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YyF,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+vm_compute in D;injection D as<- <- <-.
change(Some 6349299548827=Some k)in P;injection P as<-.
exact(Yfi _ _ _ _(QdYH.YlGA F)).
+exact(Yfi _ _ _ _(YLt _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:Yb2 merge_program s YyF n ->Yb2 merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YQZ merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:Yb2 merge_program s YyF n ->outer_entries s M ->
Yb2 merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qc9.YbL u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:Qc9.YbL u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply Ykhk;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply Ykhk;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YGU _ finish _ 2 x Mx);[|exact(@Ye6 F _ YLt finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye7h c)Le)].
refine(@Ye7i F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(price_round Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->Yb2 merge_program s YyF n ->outer_entries s M ->
Qc9.YbL s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YUJ;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YQZ merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdYQ.

Module QdYR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QF7 QaE Qat Qag Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I Qch Qao Qbl QcH Qdq Qb0 Qrm Qwt QEV Qou QeD Qax QmP QIM QUV QH8 QRF Qb1 Qar Qez Qbo Qaw Q22 Qc5 QJQ Qdi QbH QmA Qky QYB QgV QjW Qde QNo QgS QdT QY8 Qjw Qgj Qc6 Qdp Qjn QZ QZl Qdb Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qol QT QU Qcc Qan Qvb QmK Qre Qai Qc1 Qwh QeW QdS QjY Qad Qay QtY QPo Qlz QaH Qa5 Qaq QaO QZ0 QjN QeJ Qbr QjP QaV Qco Qac QbO Qko Qae Qxr QiK QVs Qwn QBP Qaf QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdM3 Q7B Qd3Q Qcnn QdNI QdNM QdNL QdNQ Qvw Qb8w QoX QCJ QYQ.
Open Scope N_scope.
Import QdX8 QdX7 QdWP QdWQ QdNR Qgk QdX5 QY QnM QhV.
Import finite_map.
Import mlstring.
Import QdX9 QdXA Q21 QXb Qab.
Import words.
Import QdYP QdYL QdYQ QdOZ QeO Qfm QiJ QdNY QdOd Qgk.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Ykms.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Definition YlGE:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YlGF:priced_merge(union_allowance inner_limit)inner_limit=YlGE.
Proof. vm_compute;reflexivity. Qed.
Theorem YlGG:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->
Qc9.YbL s merge_program YlGE).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(Yktq Yc3 YfK))).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&Fc&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(Ykmr _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_&Outer).
rewrite<-YlGF.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition YlGH:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YsD sys ->Yb2 YsD sys merge_program YlGE).
Theorem YlGI:YlGH.
Proof.
refine(YbZ _ _ _ YlGG).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YlGE.
End QdYR.

Module QdYS.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP.
Lemma YlGJ {F} outside mark p(sys s t:state 64 F):
forallb(YaG mark outside)(functions guestAst)=true ->
forallb(YaG(fun q=>negb(separated mark outside q))(outside_names YCh))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside q))(outside_names YCh)(Yh guestFn_process_transaction)=true ->mark p=true ->
code sys=Yi ->reached(Yh guestFn_process_transaction)sys p s ->
reached(Yh guestFn_process_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YCh)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(Ydb4 mark outside Closed root sys p s
(YTi mark outside Closed root sys p s C Safe A Live)Hit C p t
(YTi mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.
Import Q0f Qam QaL.
End QdYS.

Module QdYT.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QVA QcP Qbv Qam QaL QdYS.


Definition YlGK(p:prog 64):=match p with
|Seq panLang.Skip(DecCall k One f _(Seq _(Dec j One _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(j=strlit "frame")
|_=>false end.
Definition outside_process:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCh).




Definition YlGL:=outside_names(map strlit["process_message_call";"process_unchecked_system_transaction"]++YCh).
Example wrapper_tables:
forallb(YaG YlGK YlGL)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated YlGK YlGL q))(outside_names YCh))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated YlGK YlGL q))(outside_names YCh)Yal=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlGM {F}(sys s t:state 64 F):
code sys=Yi ->reached Yal sys Ybf s ->reached Yal sys Ybf t ->s=t.
Proof. destruct wrapper_tables as(A&B&C);exact(YlGJ YlGL YlGK Ybf sys s t A B C eq_refl). Qed.
End QdYT.

Module QdYU.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY.
Local Opaque evaluate Yi guestAst.
Import QYA QdYT.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yal sys).
Hypothesis Sources:Y9i start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->YWV s ptr.
Proof. intros T R N;exact(proj1(Yj0b start s ptr lower Map Sources(fun z=>Warm z ptr)T(YNZ _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yal sys Yhm wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=Ybi s msg 40=Ybi wrapper base 40.
Lemma route_low s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")msg ->YWV s msg/\low s msg) ->
reached Yal sys(YqY(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YUP entry u p C Prefix)as(Slot& ->);apply YbS8 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypq entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybi,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")m ->YWV s m) ->
reached Yal sys creation_call last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en/\reached Yal sys Yhm en/\Ya en(strlit "msg")msg/\Yj last msg 40=Yj en msg 40.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YNZ _ _ Top _ _ At0)as At.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypq en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->
reached Yal sys Ye1 s ->Ya s(strlit "msg")msg ->
exists en,clock s<=clock en/\reached Yal sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 40=Yj en msg 40.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YNZ _ _ Top _ _ R0)as R.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Yl6 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Ytx _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0y _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yal sys Ych s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 40=Yj v msg 40)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybi in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybi,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdYU.

Module QdYV.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->YlM u ->
source_work YI YV(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y0b root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Yb7 rate root start YV terminal.
Hypothesis Done:forall s t,reached root start YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
 
Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->~YlM u ->
rebate u<= (4+cheap)*(n-1)+dear*p.
Theorem refund_loop:forall n p s r t k,Yft s n ->P s p ->has_heap s ->reached root start Yca s ->mapped s ->YlM s ->
evaluate(Yca,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yca s=Some k ->
k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlM x ->has_heap x ->evaluate(Yca,x)=(r,t) ->source_work YI Yca x=Some h ->
h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root start YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yca u=Some h ->evaluate(Yca,u)=(r,t) ->
4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9p _ _ _ B)]).
assert(Next:reached root start Yca u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlM u))as[Active|Off].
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
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)];
change(While Yar YV)with Yca in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
End Ledger.
End QdYV.

Module QdYW.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QeZ Qwj Qap QbI QaE QaF QFh QFt Qf4.
Local Opaque evaluate Yi.

Import Qc4 Qdh Q2p.
Theorem YlGN {F}(s t:state 64 F)b j h k:
mapped s ->evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YsU s t(opcode_failed b j h) ->~YbS s t k ->YRL t.
Proof.
intros M Run Work Event Placed.
destruct Event as(pc&z&exn&Pc&Fetch&Grade&Fail&_).
destruct(YnJ s t k(proj1 M)Run Work)as[Clean|(pc' &u&byte&n&Pc' &Fetch' &Call&W&End&Cost)].
{ contradiction. }
rewrite Pc in Pc';injection Pc' as<-.
set(at_call:=Ybm(Ya5 s)pc)in*.
rewrite Fetch in Fetch';injection Fetch' as B.
destruct(Yhj at_call u _ n(proj1 M)Fetch Call W)as(y&price&G& [(rv&Ret&_)|(ex&m&Raised&Handler&_)]).
- rewrite Fail in Ret;discriminate.
- rewrite Fail in Raised;injection Raised as<- <-.
set(en:=Ya0 at_call(w2w b))in Fail.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Fail(M:mapped en)).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhs caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv& -> &Slot&Body&Out).
change(YRL(Yl t));rewrite End,Out;exact(YahF _ _ _ Body).
Qed.
Definition cold {F}(s:state 64 F):Prop:=forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yhd s ev rec=0.
Lemma YlGO {F}(s:state 64 F):YRL s ->cold s.
Proof. intros St ev rec A R;exact(YfVE s ev rec R St). Qed.
End QdYW.

Module QdYX.
Import QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk QWS QNW Qvz Qh3 QpP QbNF QcJu QdW QhT QcJs QbNn QbNo Q50 QbDA QbCw QbRy QbS2 QEe QcJt QgZ QbBm QbBl QbMN QbMM QbHw QbHv QbHa QbHu QbHo QbHj QT7 QRu QayS QayR QayU Qawt Qc1 Q8O QJ8 Qjg QZ5 QbMQ QbHi QcM QbSL QbSM QbHn.
Import QGW QAT QGa FirstDirectRows QcKG QcNf QcKy QcNV QcKF QcJv QcJp Q7Y.
Import QcPd QUG QcPP QcPe QbrK QbSP Qca8 QXy Qcnx QSv QXa QdDv QTw Qqo QSZ QXc QCa QdN9 QdNA QAC QMS Qy3 Qnc Qk2 QqA QIT QFQ Qmg Qp8 QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW QpO Qhq QOb QJN QVw Q9Z QUy QhB QvX QDT QRa QTp QyU Qxx Qrj QakS QQu Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QWx QUD Qb9d Q7p QJB QpC QwW QBz Qmd QiG Qog QqM Qx7 Qq7 QcD QBN QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QnE QCg Qqa QtD QEr QDF QCq QoQ Qkg QwC QCD QDB Qb8 QiU QDw Qfi QFS QBc QGB QG2 Qeh Qmw QGS Qxk QGT QBp QkG QEN Qpa QEa QAh QFc QLf QHR Q39 QRR Q2u Q2I QVk QuA Q4T QAf QKL QWo Q9s QbDc QbDd QbDe QbDf QbDg QbDj QFh Qvg Qpe QLa QK5 Qxp QLT QmA Qky QLN QxI QxO QEW QOa Qpt Qrg QDk QSx QCI Q09 Qsj QsL Qob QzQ Qwc QmV QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ QcV Q4h Q7k QUJ Qvl Qta Qwr QbS QfU Qye Qfa QjQ QQa Qc9 QtP Qyo QpD QDY Q6r Q0x Qcy Qh9 QbDl QUf QaF4 QjD Qor QlN QVF Qdv Q8r QeS QnF Qdo QbK Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qjm Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QiY QfQ QrR Qkh QpJ QyX Qph QjW Qr4 Qw0 QxT QkS QfM Qyu QxD QyY QzN QAr Qig QbD QdU QsK QoV QaP QkY.
Import QjK Qt6 Qe5 QiS Qzt Qvk MessageFields Qim QNk Qll QFo QvU QV7.
Import QJb QJU QOG Qdk QVA QzH QhP QEG QEL Qx0 QeX Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qx4 QnV QbL Qbf QAM Q5g QGt QSN QSk QTL QdK QmD Qxv Q89 QoH QbPx QU3 QVo Qyn Qk8 QwT Qj6 Qda Quj QCt QLS QL0 QEX QHh Qm0 Qzj QoM QMk Qpj QwB QKE Qq9 Qji QY2 QZu QyG QZj QZi QZv QZw QY3 QAY QL6 QmO Qma.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qki QfA QA9 QCC QmC QH5 Qeg QYZ QY0 QXj QYz QY1 QYK QWC QJR QLB QUg QlB QEz QbPy QXY QWt QTH QbsP QbsT Qca9 QcaB QNd QbrC Qbr4 QbVy Qm5 Qpd Qee QuK QlZ QkC Qmh QcaA QcaC QbrA Quq Qbs5 QdZ QC2 QOr QDW QjE QoU Qk5 Qwi QbfC Qka QO5 QZs Q5w Qwn QcaK QcaL QjM QnI QtU Qbsd Qbsw Qbsr QbfK Qbsc QcO0 QfW QcaJ Qxg Q7r Qbs6 QbtO QxQ QjP Qa51 QJd QD5 QQ1 QcaD QcaE QcaI Qkl QRT QqX QuH Qjf QdD Qj1 QcaM QbRQ Qk0 QcOf QcOF QtX QcMx Qe7 QLn QkP Qt4 Qvr Qkt QPH QAu Qru Qrt Qiv QmG QDr Q1K Qxf QXV Q6W Qr2 QwP QMa QCN QVE Q3H QhY QSW Qyx Qyr QWE QQZ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qnk QcH Qn5 QgL Q6P QeI Qgr Qbo Qmc Qcp QWR Qjl.
Import lemmas.
Import asm.
Import alignment.
Import Qkz Q1p QIQ QVN QMM Q3y Qrf Qtq QsA Qtg Qtp Qtu QsY Qsf Qtk Qtj Qtt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlT Qo3 Qid Qlc Qng QpA Qme Qrn QoC Qpz QrK Qi4 QiF Qqj Qfv Qse Qok Qne QcL Qcd Qkv.
Import QfV Qtd QoI BBCopy Qhl.
Import SourceSemantics.
Import Qjk Qn2 BBPc Q6Y QpS QQT Q1q QAt QuP QpI Qil Qe4.
Import QoP Qjj QSX QOl QWf Q7c Qco1 Qw1 QkR QbsD QJj QZ1 Qbtc Qbtz Qbu5 QVs QbEW QcLu QcM3 QbEJ Qcb QXU QcaP QcaR QcXT QbbM QbbP QbbL Qbtv QbfV QbtK Q6A Qly QcaU Qbtu QbbQ QYQ QcNA QcLf QcLg QCd Qsz Qe8 QzR QcaW QcN7 QbbT QVg Qbtf QME Q0y QpW QbJ QUv QN7 QcLc QcN6 QcNF Quo Qcaa QbeP Qbti Qbtl Qbtj QQG QL3 QIG QEF QQA QbNG Qsu QbT Qbeg Qbtn QkE QbeU QPc Qgu QFs QAe QcaN QmS QYG Qbtq Qya QOM QBd Qbtk Qbew Qbtr QON Qbev QB2 Qbts Qbsq Qbff QbfM Qx2 QeE Qar Qb6 Qhh QBY QcaV QcaX QcaY QcaZ Qcab Qcac Qcad QcaO Qcae QcaT QcZ QbY Qqi Qjv Qi8 QXd Qf5 Qa9S QGL QnY QkN QxX QbPQ QyA QEm QCi QCZ Qju Q4W Qlx QiN Q3r QOR QTI QdDq QfY QWY Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff QnH QUl QbU Qi3 QaO Qjq QkF QcW Qbp QbX QdB Qf4 Qkr QkD QdL Qhz QhL QeY QeZ Qlu Qbq QJa QJe QII QK3 QqB Qdy QKy Qwk QadF Qxa Q7F Qjp Qrs QbCQ QRl Qa0 Ql5 Qqn QbCS QbCR Qe2 QbCV QGQ Qzm QwR QwY QbI Qd3 QBk QHS Qc4 QNm QA5 Qkn Qgy QJp QLg QkA Qcz QcO QHT QO6 QN4 QCs Qym QqE QJg Q6j Qiu QbCW Qu5 QDS QKI QbCO QBl Qgl Qbu QbCP QVd QjR Qkw Qgw QaFW QxS Qdt QRi QD8 QQ8 Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QbCf QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo QbCp QE0 Qc2 QGw QnL QaZ Qa6 Qh7 Qqx Qro Qb3 Qqm Qd9 Qba Qar0 Q4w Q6l Q5Q QcA QaK QhR Qc0 QP7 QbCk QbCl QQx QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT QbBe Qe3 QdQ Qr6 Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qnr QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qk4 QbC2 QbC4 QbC5 Qo2 Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qj7 QbF Qnz QbCg QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QN2 QGK QiP QeN Qet Qfb Qbs Qgo QfD Qg5 QgX Qaf Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx.
Import QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 Qdb.
Import Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek Qau QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo QcF QaR Qnt Q5m Qbr6 QbrU QbXI QgA Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG QZ Qxq Qit Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu QjT Q60 QdDs Qbr7 Qbr8 Qbr9 Qco2 QcaS QPC QPI QSS QPX QUI QUP QUQ QUZ QUO QUR QXk QZW QJu QB6.













Import QJu QB6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXk QdYW.
Definition YlGP {F}(x y:state 64 F)n:=(Ykji(dec_clock x)y/\exists m,Yft y m/\m+98<=n) \/
(exists m l,frames x l/\frames y(Datatypes.S l) /\Yft y m/\m+98<=n) \/(Ykji(dec_clock x)y/\cold y).
Definition call_result {F}(s t:state 64 F)ev rec:Prop:=
Yeb s t ev rec/\Ydy t ev/\
((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev+98<=spendable s ev) \/
exists child fresh kind msg,
YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\
kind<>n2w 0/\YiQ t fresh ev rec kind msg/\Ydy t child/\
spendable t ev+spendable t child+100<=spendable s ev).
Lemma YlGQ {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->98<=spendable s ev ->
Yl5(less98 s ev)t ev rec ->call_result s t ev rec.
Proof.
intros Fr Gap Pos(Obs&Len&Cases);pose proof(Ykjn s ev Fr Pos)as Eq.
split;[exact(proj1(Ykjo s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A&B&C)|(child&fresh&kind&msg&A&B&C&D&E&G&H&I&J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem YlGR input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
eval en Yaq=Some(ValWord(w2w byte)) ->
YbR start x ->Y8 x ->YlJ x ->reached QG.entry_call start Yca x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yft x credit ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
(forall u ev rec,reached QG.entry_call start YA en ->evaluate(YA,en)=(None,u) ->
clock y<=clock u ->mapped en ->Yay x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->
(forall z rv,evaluate(dispatcher,Ya0 en(w2w byte))=(Some(panSem.Return rv),z) ->Ykjp en ev rec z) /\
(forall z exn,evaluate(dispatcher,Ya0 en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->Yjuk en u ev rec)) ->
forall e,YsU(dec_clock x)y e ->YTl e ->YTw e=false ->YS7 e=false ->
YlGP x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(Y1N _ _)Pot)as(d&Input).
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YnJ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YlR _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya6 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ywj x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
assert(Em:Ybh x)by exact(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yen x en ev eq_refl Buf)Fr Gap)as(Success&Failure).
destruct(YHZ(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:YaK(dec_clock x)ev rec tail)by exact(conj E(conj R(QjZ.Yip x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:Yjuk en(Yl y)ev rec ->spendable y ev+98<=spendable(dec_clock x)ev ->YlGP x y credit).
{ intros(Obs&_&Et&Rt&_)Debit;left;split.
2:{ assert(Bit:Yhd y ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
destruct(YkjC(dec_clock x)y ev rec tail origin stack credit 98 Nest Chain Et Rt Obs
ltac:(change(spendable y ev+1+Yhd y ev rec+98<=spendable(dec_clock x)ev+1+Yhd(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia)
(YQQ x(dec_clock x)credit eq_refl eq_refl Pot))as(m&Pm&Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YD3(dec_clock x)y j q(proj1 Mx)Run W Event).
- pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(Ykv(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct(Success z rv Body)as(Rich2&Res);change(Yl5(less98 en ev)(Yl z)ev rec)in Res;rewrite<-Ez in Res.
destruct(YlGQ en(Yl y)ev rec Fr Gap Rich2 Res)as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
+apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(Yl y)ev<=spendable en ev);lia|exact Pay].
+right;left;destruct Meter as(base&c&Mt&_).
assert(c=credit)as ->by(exact(YJr x c credit(proj1 Mt)Pot)).
destruct(proj2(Ykjr x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m&Pm&Le) &n0&Fx&Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- right;right;split;[|exact(YlGO y(YlGN(dec_clock x)y _ _ _ _ Mx Run W Event NC))].
pose proof Event as(p1&z&exn&P1&F1&_&Body&_).
pose proof(Ykv(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
pose proof(Failure z exn Body)as Put;change(Yjuk en(Yl u)ev rec)in Put.
assert(End':Yl u=Yl y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Obs&Al2&Et&Rt&Sp).
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
exact(conj Et(conj Rt Obs)).
Qed.
Definition YlGS(start:S)lower(Kind:S->S->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->YbR start x ->Y8 x ->YlJ x ->
forall credit,Yft x credit ->
forall j,source_work YI YV(dec_clock x)=Some j ->Kind(dec_clock x)y j ->
forall e,YsU(dec_clock x)y e ->YTl e ->YTw e=false ->YS7 e=false ->
YlGP x y credit.
End QdYX.

Module QdYY.
Import QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk QWS QNW Qvz Qh3 QpP QbNF QcJu QdW QhT QcJs QbNn QbNo Q50 QbDA QbCw QbRy QbS2 QEe QcJt QgZ QbBm QbBl QbMN QbMM QbHw QbHv QbHa QbHu QbHo QbHj QT7 QRu QayS QayR QayU Qawt Qc1 Q8O QJ8 Qjg QZ5 QbMQ QbHi QcM QbSL QbSM QbHn.
Import QGW QAT QGa FirstDirectRows QcKG QcNf QcKy QcNV QcKF QcJv QcJp Q7Y.
Import QcPd QUG QcPP QcPe QbrK QbSP Qca8 QXy Qcnx QSv QXa QdDv QTw Qqo QSZ QXc QCa QdN9 QdNA QAC QMS Qy3 Qnc Qk2 QqA QIT QFQ Qmg Qp8 QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW QpO Qhq QOb QJN QVw Q9Z QUy QhB QvX QDT QRa QTp QyU Qxx Qrj QakS QQu Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 QWx QUD Qb9d Q7p QJB QpC QwW QBz Qmd QiG Qog QqM Qx7 Qq7 QcD QBN QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QnE QCg Qqa QtD QEr QDF QCq QoQ Qkg QwC QCD QDB Qb8 QiU QDw Qfi QFS QBc QGB QG2 Qeh Qmw QGS Qxk QGT QBp QkG QEN Qpa QEa QAh QFc QLf QHR Q39 QRR Q2u Q2I QVk QuA Q4T QAf QKL QWo Q9s QbDc QbDd QbDe QbDf QbDg QbDj QFh Qvg Qpe QLa QK5 Qxp QLT QmA Qky QLN QxI QxO QEW QOa Qpt Qrg QDk QSx QCI Q09 Qsj QsL Qob QzQ Qwc QmV QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ QcV Q4h Q7k QUJ Qvl Qta Qwr QbS QfU Qye Qfa QjQ QQa Qc9 QtP Qyo QpD QDY Q6r Q0x Qcy Qh9 QbDl QUf QaF4 QjD Qor QlN QVF Qdv Q8r QeS QnF Qdo QbK Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qjm Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QiY QfQ QrR Qkh QpJ QyX Qph QjW Qr4 Qw0 QxT QkS QfM Qyu QxD QyY QzN QAr Qig QbD QdU QsK QoV QaP QkY.
Import QjK Qt6 Qe5 QiS Qzt Qvk MessageFields Qim QNk Qll QFo QvU QV7.
Import QJb QJU QOG Qdk QVA QzH QhP QEG QEL Qx0 QeX Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qx4 QnV QbL Qbf QAM Q5g QGt QSN QSk QTL QdK QmD Qxv Q89 QoH QbPx QU3 QVo Qyn Qk8 QwT Qj6 Qda Quj QCt QLS QL0 QEX QHh Qm0 Qzj QoM QMk Qpj QwB QKE Qq9 Qji QY2 QZu QyG QZj QZi QZv QZw QY3 QAY QL6 QmO Qma.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import Qki QfA QA9 QCC QmC QH5 Qeg QYZ QY0 QXj QYz QY1 QYK QWC QJR QLB QUg QlB QEz QbPy QXY QWt QTH QbsP QbsT Qca9 QcaB QNd QbrC Qbr4 QbVy Qm5 Qpd Qee QuK QlZ QkC Qmh QcaA QcaC QbrA Quq Qbs5 QdZ QC2 QOr QDW QjE QoU Qk5 Qwi QbfC Qka QO5 QZs Q5w Qwn QcaK QcaL QjM QnI QtU Qbsd Qbsw Qbsr QbfK Qbsc QcO0 QfW QcaJ Qxg Q7r Qbs6 QbtO QxQ QjP Qa51 QJd QD5 QQ1 QcaD QcaE QcaI Qkl QRT QqX QuH Qjf QdD Qj1 QcaM QbRQ Qk0 QcOf QcOF QtX QcMx Qe7 QLn QkP Qt4 Qvr Qkt QPH QAu Qru Qrt Qiv QmG QDr Q1K Qxf QXV Q6W Qr2 QwP QMa QCN QVE Q3H QhY QSW Qyx Qyr QWE QQZ.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qnk QcH Qn5 QgL Q6P QeI Qgr Qbo Qmc Qcp QWR Qjl.
Import lemmas.
Import asm.
Import alignment.
Import Qkz Q1p QIQ QVN QMM Q3y Qrf Qtq QsA Qtg Qtp Qtu QsY Qsf Qtk Qtj Qtt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlT Qo3 Qid Qlc Qng QpA Qme Qrn QoC Qpz QrK Qi4 QiF Qqj Qfv Qse Qok Qne QcL Qcd Qkv.
Import QfV Qtd QoI BBCopy Qhl.
Import SourceSemantics.
Import Qjk Qn2 BBPc Q6Y QpS QQT Q1q QAt QuP QpI Qil Qe4.
Import QoP Qjj QSX QOl QWf Q7c Qco1 Qw1 QkR QbsD QJj QZ1 Qbtc Qbtz Qbu5 QVs QbEW QcLu QcM3 QbEJ Qcb QXU QcaP QcaR QcXT QbbM QbbP QbbL Qbtv QbfV QbtK Q6A Qly QcaU Qbtu QbbQ QYQ QcNA QcLf QcLg QCd Qsz Qe8 QzR QcaW QcN7 QbbT QVg Qbtf QME Q0y QpW QbJ QUv QN7 QcLc QcN6 QcNF Quo Qcaa QbeP Qbti Qbtl Qbtj QQG QL3 QIG QEF QQA QbNG Qsu QbT Qbeg Qbtn QkE QbeU QPc Qgu QFs QAe QcaN QmS QYG Qbtq Qya QOM QBd Qbtk Qbew Qbtr QON Qbev QB2 Qbts Qbsq Qbff QbfM Qx2 QeE Qar Qb6 Qhh QBY QcaV QcaX QcaY QcaZ Qcab Qcac Qcad QcaO Qcae QcaT QcZ QbY Qqi Qjv Qi8 QXd Qf5 Qa9S QGL QnY QkN QxX QbPQ QyA QEm QCi QCZ Qju Q4W Qlx QiN Q3r QOR QTI QdDq QfY QWY Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff QnH QUl QbU Qi3 QaO Qjq QkF QcW Qbp QbX QdB Qf4 Qkr QkD QdL Qhz QhL QeY QeZ Qlu Qbq QJa QJe QII QK3 QqB Qdy QKy Qwk QadF Qxa Q7F Qjp Qrs QbCQ QRl Qa0 Ql5 Qqn QbCS QbCR Qe2 QbCV QGQ Qzm QwR QwY QbI Qd3 QBk QHS Qc4 QNm QA5 Qkn Qgy QJp QLg QkA Qcz QcO QHT QO6 QN4 QCs Qym QqE QJg Q6j Qiu QbCW Qu5 QDS QKI QbCO QBl Qgl Qbu QbCP QVd QjR Qkw Qgw QaFW QxS Qdt QRi QD8 QQ8 Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QbCf QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo QbCp QE0 Qc2 QGw QnL QaZ Qa6 Qh7 Qqx Qro Qb3 Qqm Qd9 Qba Qar0 Q4w Q6l Q5Q QcA QaK QhR Qc0 QP7 QbCk QbCl QQx QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT QbBe Qe3 QdQ Qr6 Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qnr QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 Qk4 QbC2 QbC4 QbC5 Qo2 Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qj7 QbF Qnz QbCg QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QN2 QGK QiP QeN Qet Qfb Qbs Qgo QfD Qg5 QgX Qaf Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx.
Import QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2 QbH QfC Qa1 Qdb.
Import Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae QbN QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qc6 QdS QeK QcC Qek Qau QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo QcF QaR Qnt Q5m Qbr6 QbrU QbXI QgA Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG QZ Qxq Qit Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu QjT Q60 QdDs Qbr7 Qbr8 Qbr9 Qco2 QcaS QPC QPI QSS QPX QUI QUP QUQ QUZ QUO QUR QXk QZW QJu QB6.













Import QJu QB6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXk QdYW QdYX.
Theorem YlGT input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YS0[60;59]start lower ->
forall byte,(byte=244 \/byte=250) ->YlGS start lower(Yxb byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC&pc&b&Byte&Pc&Fetch&NE&NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Loop.
assert(Writer:List.In byte Yfw)by(unfold Yfw;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(YlGR input ctxt s0 k b x y credit j pc D ltac:(destruct Kind as[->| ->];discriminate)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Frame:Yl en=Yl x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(YXX input ctxt s0 k lower byte _ D Writer(Yj0V start lower byte Core Which)
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:YoK en).
{ exact(Yqz(Ybm(Ya5(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(YpS bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame AW)
as(child&cur&aa&ak&_&_&_&St&L).
pose proof(proj1 L)as T.
pose proof(Yh7 _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:Yay en ev rec)by(change(Yay(Yl en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YCf en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(Yk5 input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:Y8 en)by(change(Y8(Yl en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached YA en(Yh(Yaz(w2n b)))h ->Yl h=Yl en ->
YifF h(Yaz(w2n b))ev rec).
{ intros h Hit H;exact(YifI input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(Yjuq(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos&Res);split;[exact Pos|change(Yl5(less98 en ev)(Yl z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(Ykjw input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned r eq_refl).
- refine(Yjup(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(Yj0U input ctxt s0 k en lower en h(w2n b)z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia)Kind H Body Buf Ga Men Fr Gap Ex(Writes h Hit H)Aligned eq_refl).
Qed.
Theorem YlGU input ctxt s0 k lower byte:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
byte<>253 ->List.In byte Yfw ->dispatch_ready byte(Ykjz lower byte)start lower ->
YlGS start lower(Yxb byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC&pc&b&Byte&Pc&Fetch&NE&NS).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Loop.
refine(YlGR input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR)Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(YXX input ctxt s0 k lower byte _ D Writer Ready
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite<-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem YlGV input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->YBk start lower ->
forall byte,(byte=241 \/byte=242) ->YlGS start lower(Yxb byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(YlGU input ctxt s0 k lower byte D).
{ destruct Which as[->| ->];discriminate. }
{ unfold Yfw;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap
u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(Ykk3 input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which)ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem YlGW input ctxt s0 k cut(x y:S)n pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yjw1 start cut ->reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->cut+1<clock y ->
YbR start x ->Y8 x ->YlJ x ->Yft x n ->
forall j,source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->YlGP x y n.
Proof.
intros D start(Layout&U&P&Warm&Light&Paid&Made&Clean&Wide&Above&Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
assert(C:panSem.code(dec_clock x)=Yi)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(YWw start x(proj1 M)At)as(head&Top&Past).
destruct(YaoS(dec_clock x)y j C Run W)as(e&Event&_&_).
assert(In:List.In(w2n b)Yg6D)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[[->| ->]|[->| ->]];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
pose proof(Yjw4(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(Yjw3 b In N82 N83 e Kind)as(Need&Push&Imm).
destruct(classic(Yuc(dec_clock x)b \/YtV(dec_clock x)b))as[Short|Long].
- assert(Stay:Ykji(dec_clock x)y)by(apply Ykjj;exact(YkjW input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
right;right;split;[exact Stay|].
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
destruct e as[q|b0 q|b0 q h].
+exfalso;apply NC;exact(YD3(dec_clock x)y j q(proj1 Mx)Run W Event).
+exfalso;pose proof Event as(p1&z&rv&P1&F1&_&Body&Ez).
pose proof(Ykv(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
destruct Bank as(ev&rec&tail&origin&stack&Live&Nest&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(YjuR(Ybm(Ya5(dec_clock x))pc)z ev rec b rv In Short Mx Fr(proj1 Live)Body).
+exact(YlGO y(YlGN(dec_clock x)y _ _ _ _ Mx Run W Event NC)).
- assert(Wr:Yxb(w2n b)(dec_clock x)y j).
{ split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
destruct Which as[V|Q].
+exact(YlGV input ctxt s0 k(cut+1)D U P Warm Light Paid _ V head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
+destruct Light as(_&_&_&_&_&_&Look).
exact(YlGT input ctxt s0 k(cut+1)D U P Warm Look _ Q head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
Qed.
End QdYY.

Module QdYZ.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl.
 
Definition Y0E {F}(s:state 64 F)q:=exists n l b,Yft s n/\frames s l/\
b<=32/\(b=32 \/cold s) /\q=n+64*N.of_nat l+b.
Lemma YGB {F}(s:state 64 F)n l:Yft s n ->frames s l ->Y0E s(n+64*N.of_nat l+32).
Proof. intros P L;exists n,l,32;exact(conj P(conj L(conj(N.le_refl _) (conj(or_introl eq_refl)eq_refl)))). Qed.
Lemma YlGX {F}(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->Y0E s q ->Y0E t q.
Proof.
intros M G(n&l&b&P&L&B&C&Q).
exists n,l,b;refine(conj(YQQ s t n G M P)(conj(YS3 s t l M G L)(conj B(conj _ Q)))).
destruct C as[->|C];[left;reflexivity|right].
intros ev rec A R;unfold YF in A;rewrite G in A,R.
unfold Yhd,Qba.Ybi,Yj;rewrite M;exact(C ev rec A R).
Qed.
End QdYZ.

Module QdYa.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e QdYV QdYZ.
 
Definition liquid {F}(s:state 64 F)ev:=Ybi s ev 64+Ybi s ev 192.
Lemma YlGY {F}(s:state 64 F)n p ev:
Yft s n ->Y0E s p ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
liquid s ev+1<=n/\n<=p.
Proof.
intros P(m&l&b&G&_&_&_& ->)Live.
pose proof(YJr _ _ _ P G)as<-.
split;[|lia].
destruct P as(e&rec&chain&H&R&Chain& ->).
rewrite Live in H;injection H as<-.
inversion Chain;subst;unfold liquid,Ygz;cbn[List.fold_right];unfold YGA;cbn[fst snd];lia.
Qed.
Lemma YlGZ {F}(s:state 64 F)n p ev cheap dear left:
Yft s n ->Y0E s p ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
left<=liquid s ev ->
(4+cheap+dear)*left<=(4+cheap)*(n-1)+dear*p.
Proof.
intros P Q H L;destruct(YlGY _ _ _ _ P Q H).
rewrite N.mul_add_distr_r;apply N.add_le_mono;apply N.mul_le_mono_l;lia.
Qed.

Section Spend.
Context {F:Type} (root:prog 64)(start:state 64 F)(cheap dear terminal rate:N).
Hypothesis Steps:Y0b root start.
Hypothesis Rounds:QdYV.ledger_rounds root start Y0E cheap dear rate.
Hypothesis Dear:Yb7 rate root start YV terminal.
Hypothesis Done:forall s t,reached root start YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV(dear*98).
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->~YlM u ->
left u<=liquid s ev.
Theorem YlGa s t k n p gas:
Yft s n ->Y0E s p ->n<=gas+2 ->p<=gas+130 ->
has_heap s ->reached root start Yca s ->mapped s ->YlM s ->
evaluate(Yca,s)=(None,t) ->source_work YI Yca s=Some k ->
k+rate*room t<=4+(4+cheap)*2+terminal+dear*130+(4+cheap+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Done Close left.
intros Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yca x ->mapped x ->YlM x ->clock x<>0 ->
Yft x m ->Y0E x q ->has_heap x ->evaluate(YV,dec_clock x)=(None,y) ->~YlM y ->
(4+cheap+dear)*left y<=(4+cheap)*(m-1)+dear*q).
{ intros x y m q R Map Run Time G Bank Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
exact(YlGZ x m q ev cheap dear(left y)G Bank Global(Close x y ev R Map Run Time Global Mem Step Stop)). }
destruct(refund_loop root start Y0E cheap dear terminal rate Steps Rounds Dear Done
(fun y=>(4+cheap+dear)*left y)Final n p s None t k Pot Q Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _(4+cheap)A)as L;pose proof(N.mul_le_mono_l _ _ dear B)as U.
pose proof(N.mul_le_mono_l gas(gas-left t+left t) (4+cheap+dear)ltac:(lia))as V.
rewrite N.mul_add_distr_l in L,U,V;rewrite N.mul_add_distr_r in V at 1;lia.
Qed.
End Spend.
End QdYa.

Module QdYb.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd Qah Qb5u QmT QbF QaF QQ QaL QaE Qcu Qac Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qat Qad Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9.

Import Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(YfU,Ya5(dec_clock x))=(None,a) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
evaluate(YfL,ep)=(None,b) ->
eval(YcQ(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeG(strlit "go") (YfU,Ya5(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeG(strlit "go") (Qd1.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeG(strlit "go") (YfL,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLP;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Ygt(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import QiN Qba QdYa.
End QdYb.

Module QdYc.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd Qah Qb5u QmT QbF QaF QQ QaL QaE Qcu Qac Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qat Qad Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9.

Import Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh QdYb QY Qc5.
Import lemmas.
Import QiN Qba QdYa.

 
End QdYc.

Module QdYd.
Import QkG QZ Qae QcO.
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

Import Qjj Qo3 Q9g Qd4w QWh Qkx Qd4y QPW Qyt Qd50 Qd4z Qd51 QxV Qai QdK Qik QJ QHL Qln QcUg QwU Qny QdD QN QG Qfs QpH QlU.
Open Scope N_scope.
Import ListNotations.
Import QvD Qcf Qxc.
Local Opaque evaluate Yi guestAst.
Import QkG QaF QlQ QlB Qd3e QaL QbB Qbe Qa4 QcO.

Import QdDz Qd3l Qpj Qw6 QkB Qwb QoR Qac QQ Qaj Qab QaX Qcm Qaa QaM QbI.

Import Parameters.
Import QZ QdE4 QdYc Qap QY QiN Qba.
End QdYd.

Module QdYe.
Import QkG QZ Qae QcO.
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

Import Qjj Qo3 Q9g Qd4w QWh Qkx Qd4y QPW Qyt Qd50 Qd4z Qd51 QxV Qai QdK Qik QJ QHL Qln QcUg QwU Qny QdD QN QG Qfs QpH QlU.
Open Scope N_scope.
Import ListNotations.
Import QvD Qcf Qxc.
Local Opaque evaluate Yi guestAst.
Import QkG QaF QlQ QlB Qd3e QaL QbB Qbe Qa4 QcO.

Import QdDz Qd3l Qpj Qw6 QkB Qwb QoR Qac QQ Qaj Qab QaX Qcm Qaa QaM QbI.

Import Parameters.
Import QZ QdE4 QdYc Qap QY QiN Qba.

Import Qau Qde Qcn Qai QeM QeO Qfm QiJ QdYd QdYa.
End QdYe.

Module QdYf.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Q3e Qba.
 
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Definition paid_rounds:=forall s u n p k,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->YlM u ->
source_work YI YV(dec_clock s)=Some k ->
exists p' g,P u p' /\p'+g<=p/\k+rate*room u<=g+rate*room s.
Hypothesis Steps:Y0b root start.
Hypothesis Rounds:paid_rounds.
Hypothesis Dear:Yb7 rate root start YV terminal.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=b+e ->h+o<=4+4*m+x+a+e' ->4+(j+h)+o<=4+4*n+x+b+e.
Proof. intros;lia. Qed.
Theorem YlGb:forall n p s r t k,Yft s n ->P s p ->has_heap s ->reached root start Yca s ->mapped s ->
evaluate(Yca,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yca s=Some k ->
k+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlM x ->has_heap x ->evaluate(Yca,x)=(r,t) ->source_work YI Yca x=Some h ->
h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YlM s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root start YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yca u=Some h ->evaluate(Yca,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9p _ _ _ B)]).
assert(Next:reached root start Yca u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlM u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Le&K).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+p'+rate*room u<=p+rate*room s ->4+(j+h)+owed rate r t<=4+4*n+terminal+p+rate*room s).
{ intro A;exact(ledger_step n m(p') (p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
apply Step;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)];
change(While Yar YV)with Yca in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
Definition YlGc cap tokens:=5+(4+4*cap+terminal+tokens).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem YlGd cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yft s n/\n<=cap/\P s p/\p<=tokens) ->
Yb7 rate root start(Yh guestFn_run_frames)(YlGc cap tokens).
Proof using Steps Rounds Dear SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:4*n<=4*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:p<=tokens)by lia.
replace(YlGc cap tokens)with(2+(1+((4+4*cap+terminal+tokens)+2)))by(unfold YlGc;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yca(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yca _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yca(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(YlGb n p x q u i(YQQ s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Yca _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdYf.

Module QdYg.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QeZ Qwj Qap QbI QaE QaF QFh QFt Qf4.
Local Opaque evaluate Yi.

Import Qc4 Qdh Q2p.

Import QaG QaK Qu5 QcH Qay QdYW.
Local Opaque evaluate Yi.
Section Return.
Context {F:Type}.
Definition YlGe(p:prog 64):=forall(s t:state 64 F)rv ev,
evaluate(p,s)=(Some(panSem.Return rv),t) ->YF t ev ->memory t(ev+n2w 104)%w=panSem.Word(n2w 0).
Lemma YlGf p q:no_return p=true ->YlGe q ->YlGe(Seq p q).
Proof.
intros N K s t v ev E A.
destruct(Ydq _ _ _ _ _(fun a b w H=>no_return_sound(p,a)N _ _ H w eq_refl)E)as(u&_&Run).
exact(K u t v ev Run A).
Qed.
Lemma YlGg x sh e q:YlGe q ->YlGe(Dec x sh e q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r z]eqn:T;injection E as -> <-;exact(K _ z v ev T A).
Qed.
Lemma YlGh x sh f args q:YlGe q ->YlGe(DecCall x sh f args q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:T;injection E as -> <-;exact(K _ u v ev T A).
Qed.
Lemma YlGi:YlGe(Seq(Store(Yfn(strlit "ev")104)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Proof.
intros s t v ev E A;destruct(YcO _ _ _ _ _ _ E)as(u&Run&Ret).
apply Ypb in Ret;subst t;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in A.
rewrite(proj2(Ybj _ _ _ _ Run))in A.
exact(proj1(proj2(YbH s u _(panLang.Const(n2w 0))_(n2w 0)(Ydx s _ ev 104 A)eq_refl Run))).
Qed.
Lemma YlGj:YlGe(Yh guestFn_op_selfdestruct).
Proof.
unfold Yh;cbn[guestFn_op_selfdestruct panLang.body].
repeat first[exact YlGi|apply YlGg|apply YlGh|apply YlGf;[reflexivity|]].
Qed.
End Return.
End QdYg.

Module QdYh.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QeZ Qwj Qap QbI QaE QaF QFh QFt Qf4.
Local Opaque evaluate Yi.

Import Qc4 Qdh Q2p.

Import QaG QaK Qu5 QcH Qay QdYW.
Local Opaque evaluate Yi.

Import QnY QxX Qgw QCO QdYg Qyj QZW QB6.
Lemma YlGk:Ygc(n2w 255:word 64)dispatcher=Some(YZY 255,Some(Yld(strlit "op_selfdestruct"))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGl:FLOOKUP Yi(strlit "op_selfdestruct")=Some(nil,(Yh guestFn_op_selfdestruct,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlGm {F}(s t:state 64 F)j pc(b:word 8):
mapped s ->evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->~YbS s t j ->
w2n b=255 ->eval s(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->cold t.
Proof.
intros M Run W NC Byte Pc Fetch.
destruct(YaoS s t j(proj1 M)Run W)as(e&Event&_&_).
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YD3 s t j q(proj1 M)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&End).
pose proof(Ykv s p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
unfold w2w in Body;rewrite Byte in Body.
set(en:=Ya0(Ybm(Ya5 s)p1)(n2w 255))in Body.
destruct(Yk4 _ _ _ YlGk en eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT7 _ _ en z rv(proj1 M)(Yxk _ _ YlGl)Body)as(v&last&E&Mem&G).
intros ev rec A R.
unfold YF in A;rewrite(f_equal(@globals 64 F)End:globals t=globals z),G in A.
pose proof(YlGj _ last v ev E A)as Halt.
unfold Yhd,Qba.Ybi,Yj;rewrite(f_equal(@memory 64 F)End:memory t=memory z),Mem,Halt;destruct(_=?_);reflexivity.
- exact(YlGO t(YlGN s t _ _ _ _ M Run W Event NC)).
Qed.
End QdYh.

Module QdYi.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl QdYZ QdYh.
End QdYi.

Module QdYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY QkN QxX Q2p Qnp Qdg QbPQ QyA Qj8 Qb3 QEm QaJ Qep Qc4 QaX Qbe QbF Qap Qb4 Qak QbI Qa4 QQ QN3 QE0 QbP Qbm QaE QCi QCZ QJ Qju Q4W QUl QN QG Qat Qba Qgn Qlx Qav.
Import SourceSemantics.
Import QiN QCm QCp QBR Qcn Qde Q3r Qx9 QOR QTI QdDq QfY QWY QbSO Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff Qi7 QiR QnH QUl QbU Qa3 Qbm QdQ Qi3 QaO Qjq QaL Qac QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz Qam Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ.

Import Qwk QadF Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QaF Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe.

Import Qnr QaJ QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import Ast HostMemory.
Import Qbr6 QbrU QbXI QgA QjT Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Import panSem.
Import Qxq Qit Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import alignment.
Import SourceSemantics.
Import QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.

Import Qn2.
Import QnY BBPc Q6Y QpS QnH QQT Q1q QpI QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu Q60 QPI QPC QPX QdDs Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QPI Qep QCm QCp QBR.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPC QSv QXa QdDv QPI QSS QPX QWC QEm Q4W QbI QbY Qh7 Qqi Qju Qjv Qi8 QTw Q2p QWt QbS Qat QaE Qqo QSZ QXc QCa QdN9 QdNA QJu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdYW QB6.
Theorem YlGn input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
eval en Yaq=Some(ValWord(w2w byte)) ->
YbR start x ->YlJ x ->reached QG.entry_call start Yca x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yft x credit ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
charged_call start x y pc byte ->
(exists m,Yft y m/\m+100<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YnJ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YlR _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya6 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ywj x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yen x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(Yer u y ev rec(f_equal(@Yy _)End)Next))as(Et&Rt&_).
assert(Obs:Yeb(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YHZ(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(YaoS(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:Ybh x)by exact(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YD3(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(Ykv(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
left;change(spendable(Yl y)ev+100<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply YlGO;exact(YlGN(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:Yhd y ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
refine(YkjC(dec_clock x)y ev rec tail origin stack credit 100 Nest(conj E(conj R(QjZ.Yip x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YQQ x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+Yhd y ev rec+100<=spendable(dec_clock x)ev+1+Yhd(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
End QdYj.

Module IRLowerReadDebit.

Import QBI Qgj Qqr QpF.

Import Qve Qfk QiB QzI.

Import Q0d QLu Qu0 QMt Q85 QP4 QDZ Q5k Q8e QAI QaAE.









Import Qait.

Import Qais.

Import Qnd QVR.






























Import QFL QCb.




Import Qb1z Qu4 QdF.



















Import Qadb Qadc QHk QzW Qacx Qte Qacy QuD.




Import QnT Qno.






Import Qaam Qacu.

Import Qoh.














Import Qaj3.

Import QlS QP1 QiH Qaib Qaid Qaic Qaih Qail Q9Q Qaij Qaii Qb9F Qb9G.


Import Qfl Qdd Qlf QgV QgS QfW QlC Qml Qmm Qi9 QlE Qih Qjn.

Import QhN Qmj QlV Qms Qg0 QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 Ql1 QmX Qlp QjO Qlj Qio Qn9 QpT Qnq Qmn Qv6 Qvy Qlb.


Import QAK QfV Qub QDp QrM QDD QDE QDL QDc QDd QaVe QaY8 QqF Qq2 QpH QwX Qxt Qjb QaY9 Qh8.


Import QQl QajB Qb9H QVn QwZ Q47 QsN.

Import QacH QMy Qaiu Qb9I Qb9E Qb9J.

Import QBb QsS Qfo Qxo QzF Qc5 QHj Q2Q Q1w Qvp QacR.

Import Qb9L Qb9K QOh Qqd.


Import Qyp Qaj8 QJ8.

Import QeS QnF.

Import QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qip Qhu Qm3.

Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc QjX QmN.


Import QfM Qsh.


Import Qqh Qor QqD Qla Qlm QvE QMm QiO Qft QyH QqZ Qql Qj2 QFN Qcb Ql3 QfO Qow QiY.


Import QPF QP3 Qhm.


Import QRI QHD QsB QQB.


Import Q4S Q5j Qjc QaCn Qb9U QaDr QaMy QaDs QNA QaCO QaAk QayL Qb9P QLe QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qb9T QlA Q59 Qku QOI Qb9s Qb9v Q1A.




Import Qi3 Qjq.




Import Qlu.


Import QQC QSo.

Import QUU QU7 QVb.



Import QxW QV9 QVu QPs.


Import Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.









Import QJa QJe QII QK3 QKy.



Import QXS Q0Q Q1a Qaqc Qaqd.


Import QR3.

Import QbCw.

Import QbD7 QbCy Qjd QbD6 QbCx QbAJ Qm6.

Import QbDA QbDF QbDJ QbDL Q0y.

Import QbDK QFZ Qa62 QbDI Q0Z.


Import Qon Qkd QDW QbDM.

Import Qlc QbDN Qjs QbDO.

Import QbA9 Q5f.

Import QGQ Qzm QwR QwY QHS QNm QA5 QJp.

Import QHT QO6 QN4 Qym QbAA Qaql QCs.


Import QjZ.


Import QbDQ QaiI.

Import Qb3z QbDC QbDS Qxm Q48 QbDV QqG.


Import QbEQ QAM.


Import Q3k QIg QUL QYE QJN.

Import QxX QSN.

Import QnH.


Import QbDb QSk QTL QCi QCZ.

Import Qng.

Import QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv QMT QO1 QadS.


Import QAC QW4.

Import QlN Qmr Qkh QNf Qdv QbAw QbAv.


Import QMS QuA QAf Qqi QBk.

Import QAe Qyl.

Import QQN Qwg.



Import Qy3 QbDX.

Import QVT.

Import QbEM QbDP QbDW QbEN QoB QLR Qj3.





Import QaKt Q2y Qa7b.


Import QRT QqE Qa9c QC2 QlW QjP QxQ QbEO Q7S.


Import Qvg.

Import Qpe QLa QK5 QpJ Qxp QLT QmA Qph Qky QLN QxI QxO QEW QOa.


Import QDk Qji QSx.


Import QNZ QhB.


Import Qrg Qkn Qa9S Qa9T.


Import QDT Qa9V Qa9W Qa9X Qa9Y.


Import QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs QQu Q2t Qa61 Q5L.

Import Q3O QbES QbET QVy.


Import QQ4.

Import Qwk QadF.

Import QbCQ QRl QbCS QbCR QLg QbCV.


Import QbCW.

Import QKI QBl QbCP QVd QaFW QRi QQ8.

Import Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QbCf QbCg QbCe QbCb QbCd QBo QbCp QE0 Qc2 Q7E QGw QnL Qh7.

Import Qar0 Q5Q QP7 QbCk QbCl QQx QjC QjJ Qis QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QGe Qnr QIC Qtn.

Import Qck Qr7 Qdn QQe Qcx QpG Qix QQI QAR Qd1 QkB QDO Qeu QfF QdT Qnm Qqc QBF QjB QlQ QrV.


Import QbBn QTS QbBq QbBr QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 QbC2 QiR QbC4 QbC5 QbBs QbC6 QlJ Qkf QiV QkW QhP QbC7 QbC8 QbC3 QyK QbC9 Ql4 QhL QbCA QbCD Qhw QXd QJg Q4w Q6l QM7 Qel Qa2 QjD Qnz Qo0 QbCq QbCF QQO Qx6 QUX QDe QlH QbCI.

Import QkZ QqP QbBo Qnt Q5m Qi7 QbCr QqB QbCs QbCt QbCu QTj.




Import Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW QoW.



Import QpO.


Import Qhq QfU.

Import QX0 QQt.


Import Q1G.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QYn QX3.


Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx QgA QXx QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QaR QIi QuC Qxa QdE QhQ QMU QEo QVC Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO QgN QgH Qd4 QPK QnO Qgy Qt7 QI2 QlL QwJ QdP Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2.
Import QfC Qa1 QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qc8 Qfz Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl QfZ Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun QXy QWF QUm Q8N Q8Y Q9c QpC Qgl Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA.

Import Qrb QbF2 Qk3 QbGi QbEP QbGj Qaf QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm QbHI.

Import QbEt QbEv QaZ Qaw Qig Qay QbD QdU Qdt QcK QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim QaD.
Import QNk Qll QFo QvU.

Import Qdy Qr4 QjW QV7 QeZ Qbd QjI QM8 Qg6 Qbb Qb9 QbQ Qbt QaW QbEX QPD Qxe QbJ Qfd Qad5 Qsg QD8.

Import QVw Qdh QbEr Qa6 QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QaN Qc7 QcV QbS Qqt QQi Qk5 Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd QbEs QDx QRR QGt Q2u Q2I QVk Qid Q8H Qi2 QIK QIf QdH Qb9a QO5 Qqj QakQ QoR Qwb Qpd Qfb Qnw QR1 QDq QRZ QS6 QeP QaQ QcN QbG QbZ QgB QaH QadZ Qadj Qadk Qada Q9G QOs QO4 QG8 QajT QgD.

Import QSK QWc.

Import QhE Qb8 Qe8 Qwe QjR Qcg QaiZ.

Import Q7w Q25 Qaia Qbs Qaan QaA Qaq QMI Qaiv.

Import Q8I Q7L Qaix Qaj1 Qaj4 QOd Qeb QMe Qbp Qbj Q1c Qaiw QcE Qjp QdJ Qdm Qbk QaT QeL QbE QayT Q8O Qawt QT7 Qmz Qx8 QcQ Qca QbHL QbHM QbHN QbHJ QVB QajU.

Import QDf Q3y Q7t.

Import Qpm Qiu Q8J QbRF Quo QL3 Qef QVg Q5v QA1 QdB Q0R QkF QbgK Qg7 Qa3 QbNG QpW QaI QbEK QSX QOl QcNU Q1p QGL Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf.
Import QcNc QcNV Q7Y Q52 Qw1 QkR Q7c Qcny QVd Qxf Qii.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition gas_drop {F}(h t:state 64 F)ev:=spendable t ev+100<=spendable h ev.
Lemma gas_drop_data {F}(h x y:state 64 F)ev:Yy y=Yy x ->gas_drop h x ev ->gas_drop h y ev.
Proof. intro Eq;unfold gas_drop,spendable,Ybi,Yj;now rewrite(f_equal fst Eq:memory y=memory x). Qed.
Lemma gas_drop_tail {F}(h x y:state 64 F)ev rec:gas_drop h x ev ->YhB x y ev rec ->gas_drop h y ev.
Proof. intros A(_&B);unfold gas_drop in*;lia. Qed.

 
Lemma charge_call_exact {F} e c(x u:state 64 F)ev:
mapped x ->YH ev ->YF x ev ->eval x e=Some(ValWord c) ->
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[e],x)=(None,u) ->
spendable u ev+w2n c=spendable x ev.
Proof.
intros M Fr V Arg Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&A&L&E&_& ->).
cbn[extra.OPT_MMAP]in A;rewrite Arg in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in L.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(amount&Ev&W& ->).
injection Ev as<-.
exact(YfLj(set_locals ls(dec_clock x))z ev c v M Fr V W E).
Qed.

Lemma light_pop_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=((Some(panSem.Return rv)),t) ->
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
evaluate(q,u)=((Some(panSem.Return rv)),last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _[]q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yijg ev i Fr I). }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVm body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&Ft)];[|discriminate Bad].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_access_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=((Some(panSem.Return rv)),t) ->
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj u ev i=Yj s ev i) /\
(w=n2w 100 \/w=n2w 3000) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=((Some(panSem.Return rv)),last) /\Yl t=Yl last.
Proof.
intros Mst Site Bs E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(YiAv o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yj z ev i=Yj s ev i).
{ intros i I;refine(reader_invocation body start(fun u=>Yj u ev i=Yj s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&Ft)];[|discriminate Bad].
assert(W:exists w,v=ValWord w/\(w=n2w 100 \/w=n2w 3000)).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;(split;[exact Ev|auto]). }
destruct W as(w& -> &Price).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YRU o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj Price(conj eq_refl(conj Tail Ft))))] ]].
Qed.

Lemma charge_never_returns {F} args(x y:state 64 F)v:
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")args,x)=(Some(panSem.Return v),y) ->False.
Proof.
intro E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&v0&z&_&_&_&Bad&_);discriminate Bad.
Qed.

Theorem light_tail_drop input ctxt s0 k fb T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YtO 3)T=true ->
(forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x(panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt) ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
Ydy h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Amount Root Bh U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in*;assert(Good:Yaf r)by exact Logic.I;assert(Lf:YaW r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:YhB h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1&l1&S1&M1&B1&K1&R1&F1).
apply(gas_drop_data h l1 t ev(f_equal(@Yy _)F1)).
pose proof(YpN h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(Yiji _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&K2&A2&_&R2&F2).
apply(gas_drop_data h l2 l1 ev(f_equal(@Yy _)F2)).
pose proof(YpN h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3&l3&c&S3&M3&B3&K3&Price&Loc3&R3&F3).
apply(gas_drop_data h l3 l2 ev(f_equal(@Yy _)F3)).
pose proof(YpN h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Fee:Yef(effect_function YtO 2)Yj1=true)by(vm_compute;reflexivity).
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E&Ro)|(u4&E&S4&R4)].
{ injection Ro as<-;exfalso;exact(charge_never_returns _ _ _ _ E). }
destruct(YiB2 u3 u4 h ev rec Yj1 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&_).
pose proof(YF7 h u3 u4 ev rec G3(YC9 Yj1 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt&Arg&Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg E)as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:YhB u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(YqG Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5&Ro)|(u5&E5&S5&R5)].
{ injection Ro as<-;exfalso;exact(YT8 u4 l3 _ M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
pose proof(Yijk u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:YhB u4 u5 ev rec).
{ apply(YpN u4 u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yz)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev(f_equal(@Yy _)Ft)).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfzZ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:YhB u4 z ev rec).
{ apply(YpN u4 en z ev rec(YmL u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
exact(Y2W input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(YmL u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(YF7 u4 u6 last ev rec G6(YC9 T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem light_ext_drop input ctxt s0 k fb e chg T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YtO 3)T=true ->
Yef(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->Yef(effect_function YtO 2)chg=true ->
chg=panLang.Call(Some(None,None))(strlit "charge_gas")[e] ->
(forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x e=Some(ValWord amt) /\100<=w2n amt) ->
Yaj bs tx ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
Ydy h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Shc Amount Order Root Bh Sponge U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in*;assert(Good:Yaf r)by exact Logic.I;assert(Lf:YaW r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:YhB h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1&l1&S1&M1&B1&K1&R1&F1).
apply(gas_drop_data h l1 t ev(f_equal(@Yy _)F1)).
pose proof(YpN h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(Yiji _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&K2&A2&_&R2&F2).
apply(gas_drop_data h l2 l1 ev(f_equal(@Yy _)F2)).
pose proof(YpN h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3&l3&c&S3&M3&B3&K3&Price&Loc3&R3&F3).
apply(gas_drop_data h l3 l2 ev(f_equal(@Yy _)F3)).
pose proof(YpN h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E&Ro)|(u4&E&S4&R4)].
{ injection Ro as<-;exfalso;rewrite Shc in E;exact(charge_never_returns _ _ _ _ E). }
destruct(YiB2 u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&_).
pose proof(YF7 h u3 u4 ev rec G3(YC9 chg u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt&Arg&Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg(eq_ind _(fun q=>evaluate(q,u3)=(None,u4))E _ Shc))as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:YhB u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5&Ro)|(u5&E5&S5&R5)].
{ injection Ro as<-;exfalso;exact(YT8 u4 l3 _ M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
pose proof(Yj0D u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c _ M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
pose proof(Yijk u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:YhB u4 u5 ev rec).
{ apply(YpN u4 u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yz)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev(f_equal(@Yy _)Ft)).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YdM u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&_).
assert(Cache:YfO en tx(YE bs)).
{ exact(Yi3 u5 en _ _ eq_refl Cache5). }
assert(Z:YhB u4 z ev rec).
{ apply(YpN u4 en z ev rec(YmL u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yj.
refine(YiBT input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Gap Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
Cache(YdM u5 en _ _ eq_refl Idx5)Order Kaddr
ltac:(rewrite Off;change(w2n Yz)with scratchStart;lia)ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body _ _).
rewrite Slot by exact I;lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YmL u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(YF7 u4 u6 last ev rec G6(YC9 T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End IRLowerReadDebit.

Module QdYk.

Import QBI Qgj Qqr QpF.

Import Qve Qfk QiB QzI.

Import Q0d QLu Qu0 QMt Q85 QP4 QDZ Q5k Q8e QAI QaAE.









Import Qait.

Import Qais.

Import Qnd QVR.






























Import QFL QCb.




Import Qb1z Qu4 QdF.



















Import Qadb Qadc QHk QzW Qacx Qte Qacy QuD.




Import QnT Qno.






Import Qaam Qacu.

Import Qoh.














Import Qaj3.

Import QlS QP1 QiH Qaib Qaid Qaic Qaih Qail Q9Q Qaij Qaii Qb9F Qb9G.


Import Qfl Qdd Qlf QgV QgS QfW QlC Qml Qmm Qi9 QlE Qih Qjn.

Import QhN Qmj QlV Qms Qg0 QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 Ql1 QmX Qlp QjO Qlj Qio Qn9 QpT Qnq Qmn Qv6 Qvy Qlb.


Import QAK QfV Qub QDp QrM QDD QDE QDL QDc QDd QaVe QaY8 QqF Qq2 QpH QwX Qxt Qjb QaY9 Qh8.


Import QQl QajB Qb9H QVn QwZ Q47 QsN.

Import QacH QMy Qaiu Qb9I Qb9E Qb9J.

Import QBb QsS Qfo Qxo QzF Qc5 QHj Q2Q Q1w Qvp QacR.

Import Qb9L Qb9K QOh Qqd.


Import Qyp Qaj8 QJ8.

Import QeS QnF.

Import QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei Qip Qhu Qm3.

Import QbL Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI Qj9 QdY QcX Ql8 Qjm.

Import Qfu Qo5 QoZ Qn3 Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc QjX QmN.


Import QfM Qsh.


Import Qqh Qor QqD Qla Qlm QvE QMm QiO Qft QyH QqZ Qql Qj2 QFN Qcb Ql3 QfO Qow QiY.


Import QPF QP3 Qhm.


Import QRI QHD QsB QQB.


Import Q4S Q5j Qjc QaCn Qb9U QaDr QaMy QaDs QNA QaCO QaAk QayL Qb9P QLe QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qb9T QlA Q59 Qku QOI Qb9s Qb9v Q1A.




Import Qi3 Qjq.




Import Qlu.


Import QQC QSo.

Import QUU QU7 QVb.



Import QxW QV9 QVu QPs.


Import Qae6 QSp QSy Qkr Qad4 QGi QkD QpU.









Import QJa QJe QII QK3 QKy.



Import QXS Q0Q Q1a Qaqc Qaqd.


Import QR3.

Import QbCw.

Import QbD7 QbCy Qjd QbD6 QbCx QbAJ Qm6.

Import QbDA QbDF QbDJ QbDL Q0y.

Import QbDK QFZ Qa62 QbDI Q0Z.


Import Qon Qkd QDW QbDM.

Import Qlc QbDN Qjs QbDO.

Import QbA9 Q5f.

Import QGQ Qzm QwR QwY QHS QNm QA5 QJp.

Import QHT QO6 QN4 Qym QbAA Qaql QCs.


Import QjZ.


Import QbDQ QaiI.

Import Qb3z QbDC QbDS Qxm Q48 QbDV QqG.


Import QbEQ QAM.


Import Q3k QIg QUL QYE QJN.

Import QxX QSN.

Import QnH.


Import QbDb QSk QTL QCi QCZ.

Import Qng.

Import QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv QMT QO1 QadS.


Import QAC QW4.

Import QlN Qmr Qkh QNf Qdv QbAw QbAv.


Import QMS QuA QAf Qqi QBk.

Import QAe Qyl.

Import QQN Qwg.



Import Qy3 QbDX.

Import QVT.

Import QbEM QbDP QbDW QbEN QoB QLR Qj3.





Import QaKt Q2y Qa7b.


Import QRT QqE Qa9c QC2 QlW QjP QxQ QbEO Q7S.


Import Qvg.

Import Qpe QLa QK5 QpJ Qxp QLT QmA Qph Qky QLN QxI QxO QEW QOa.


Import QDk Qji QSx.


Import QNZ QhB.


Import Qrg Qkn Qa9S Qa9T.


Import QDT Qa9V Qa9W Qa9X Qa9Y.


Import QLD Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs QQu Q2t Qa61 Q5L.

Import Q3O QbES QbET QVy.


Import QQ4.

Import Qwk QadF.

Import QbCQ QRl QbCS QbCR QLg QbCV.


Import QbCW.

Import QKI QBl QbCP QVd QaFW QRi QQ8.

Import Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QbCf QbCg QbCe QbCb QbCd QBo QbCp QE0 Qc2 Q7E QGw QnL Qh7.

Import Qar0 Q5Q QP7 QbCk QbCl QQx QjC QjJ Qis QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QGe Qnr QIC Qtn.

Import Qck Qr7 Qdn QQe Qcx QpG Qix QQI QAR Qd1 QkB QDO Qeu QfF QdT Qnm Qqc QBF QjB QlQ QrV.


Import QbBn QTS QbBq QbBr QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbC0 QbC2 QiR QbC4 QbC5 QbBs QbC6 QlJ Qkf QiV QkW QhP QbC7 QbC8 QbC3 QyK QbC9 Ql4 QhL QbCA QbCD Qhw QXd QJg Q4w Q6l QM7 Qel Qa2 QjD Qnz Qo0 QbCq QbCF QQO Qx6 QUX QDe QlH QbCI.

Import QkZ QqP QbBo Qnt Q5m Qi7 QbCr QqB QbCs QbCt QbCu QTj.




Import Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 QbW QoW.



Import QpO.


Import Qhq QfU.

Import QX0 QQt.


Import Q1G.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QYn QX3.


Import QBu Qwr QxS QGE Qvf Qep Qfa Qta QBW QBX QFt QGd QjQ Qye QiN QF9 QFR Qi8 QbY QGx QIs QzB QqN.



Import QqR QcP QDY QnV Q0s Q2P QJA QKS Q3q QTe Qnu Q4a QYO Q3T QZ4 Q4l Q2e QLI Qf0 Qb9y QYC Qy0 QbK Qgh QbA1 Q68 QzA Qmy.

Import Qsx QKD QPe Qb9h QbA2.

Import Q2f QgO QiX.


Import Qn6 Qd5 QbA8 QRG QAw QWH Qpt QEk QDa.

Import QmS QoA.


Import Qmi Qsk QbAB Qf4 Qxi QkT Qu1 QbAO QbAN QbA6 QOK QwI QeX Qmk QgT Qgv Qn8 QiZ Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qw4 QoT QyD Qdj QO0 QKT Quy QdI Qoe.

Import Qxy QaCj Qlt Qec Q5s QRq Q58 Q5e QaBh QaO QSs QFs Qyy QR4 QRt QSd QvH QSe Qys QLq Qgf Qsp QPj QgP QRX QxG QSI QSf QTf QlP QJn QTb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QeT QWm QWb QoX QfB QpK QW9 QV3 QW0 Ql2 QabT QfK QXI Q3h QUT QabZ Qabd Qaba Qib Qdo QbEV QbEW QdL QI8 QIu Qbc Qacq QadB QadC QadD QUx QaAD Q6j Qaqx QtM Qqx QgA QXx QbBw QbBb Q7F Qrs QaMi.

Import QbDa QbCU Q4m QgF QkM QbCO Qd3 QUy QDS QaR QIi QuC Qxa QdE QhQ QMU QEo QVC Qoy Qb49 Qj7 Qo2 Qb4A QPb QPM QoN QN2 QGK Qkm QVx QiD Q1X Qb7X QbEu QQT.

Import QjH Qmp QMH QPY Q1W QvI QacJ QaZX Q8M Qde Qcn QaEy Qfc Qiw QLE QTJ Qjt QjU QaqR Qd9 QU6 QVF QkS Qiy Ql9 Qce Qb7 QdO Qro QKL QL9 Qk1 QN6 Qqm Qcz Quj Qda QcO QgN QgH Qd4 QPK QnO Qgy Qt7 QI2 QlL QwJ QdP Q1l Qjy QmD QNg QbEw QbBO QfN QsJ QbDT QRN QiP QwM Qdk Qnc QdK QaqS Qj4 QdG QU8 QwG Qet Qcy Qh9 QkA QFh QWI QeN Qzg Q2G QIl QPZ QaV Qgo QfD Qg5 QgX Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv.
Import QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax Qa9 Qf2.
Import QfC Qa1 QbC Qdb Qfs Qf1 Qdi QeB Qbx QaY QbN QcT Qey Qd2 Qdp Qbl Qc6 QdS QeK QcC Qek Qc8 Qfz Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ Qb2 Qcl QfZ Qb1 Qgm QcF QiM Qkc QfQ Qcs Qcv Qf7 Qgg QcB Qcw Qj0 QgK QFb Qsm QiL QYc QOg QAn Qxj QBs Qx1 QgG QcW QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QwC QYU Q6i Q7K Qun QXy QWF QUm Q8N Q8Y Q9c QpC Qgl Qba QwW QBz Qmd QiG Qa0 Qog QqM Ql5 Qkl QnE Qq7 QcD QBN Qk4 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QoQ Qkg Qbh QCD QDB QiU QDw Qfi QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qxk QBp QkG QGT QjE.

Import QYd Qadq QBJ QajI QajN QajR Q8Z.


Import Q8D QajE.

Import Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU QEN QadY Qadl.

Import QEs QFc Qhz Q2H Qbf Q5l Qadp QXn QLf Q8j QajX Qiz Qajn QajW.

Import QbF1 QAX.

Import QZA.

Import Qrb QbF2 Qk3 QbGi QbEP QbGj Qaf QbGk QbGn QQH QAh Qf5 QbGo QbGp QbGg QoU QbGq QbGu QbGx QHR QajV QbGX QbH2 QiE Qus Qau Qjv QkN QbH3 QbH4.

Import QbH5 QbH6 Qps Qcm QbHI.

Import QbEt QbEv QaZ Qaw Qig Qay QbD QdU Qdt QcK QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim QaD.
Import QNk Qll QFo QvU.

Import Qdy Qr4 QjW QV7 QeZ Qbd QjI QM8 Qg6 Qbb Qb9 QbQ Qbt QaW QbEX QPD Qxe QbJ Qfd Qad5 Qsg QD8.

Import QVw Qdh QbEr Qa6 QbH Qav QakH Qx7 Qa56 QNd Qa55 Qa53 Qbr QaN Qc7 QcV QbS Qqt QQi Qk5 Qa7 Qbi.

Import QD5 QQ1 QT3 QJd QXU QbEU QCd QbEs QDx QRR QGt Q2u Q2I QVk Qid Q8H Qi2 QIK QIf QdH Qb9a QO5 Qqj QakQ QoR Qwb Qpd Qfb Qnw QR1 QDq QRZ QS6 QeP QaQ QcN QbG QbZ QgB QaH QadZ Qadj Qadk Qada Q9G QOs QO4 QG8 QajT QgD.

Import QSK QWc.

Import QhE Qb8 Qe8 Qwe QjR Qcg QaiZ.

Import Q7w Q25 Qaia Qbs Qaan QaA Qaq QMI Qaiv.

Import Q8I Q7L Qaix Qaj1 Qaj4 QOd Qeb QMe Qbp Qbj Q1c Qaiw QcE Qjp QdJ Qdm Qbk QaT QeL QbE QayT Q8O Qawt QT7 Qmz Qx8 QcQ Qca QbHL QbHM QbHN QbHJ QVB QajU.

Import QDf Q3y Q7t.

Import Qpm Qiu Q8J QbRF Quo QL3 Qef QVg Q5v QA1 QdB Q0R QkF QbgK Qg7 Qa3 QbNG QpW QaI QbEK QSX QOl QcNU Q1p QGL Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf.
Import QcNc QcNV Q7Y Qw1 QkR Q7c Q52 Qcny QdDr QPX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import IRLowerReadDebit.

Theorem YlGo(op:account_operation)input ctxt s0 k lower(s t:S)ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->(op=ReadBalance \/op=ReadHash) ->
eval s Yaq=Some(ValWord(YRg op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf s ev rec ->Ydy s ev ->
evaluate(dispatcher,Ya0 s(YRg op))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&LF&LH).
assert(Route:exists cost,Ygc(YRg op)dispatcher=Some(cost,Some(Yld(Yemj op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(Yemj op)=Some([],(Yh(YgG8 op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YUK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
refine(QB6.YkjF s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(YRg op))))in*.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x(panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;exists c;split;[exact C|destruct Which0 as[->| ->];vm_compute;discriminate]. }
change(gas_drop h y ev);destruct Which as[->| ->].
- exact(light_tail_drop input ctxt s0 k _ YCl h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tail_meter_checks)Amount Site Bh U P Body Time Al).
- exact(light_tail_drop input ctxt s0 k _ QjA.hash_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tail_meter_checks)Amount Site Bh U P Body Time Al).
Qed.

Example size_charge_shape:YBo=
panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)]].
Proof. vm_compute;reflexivity. Qed.

 
Theorem YlGp input ctxt s0 k lower(s t:S)ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 59)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf s ev rec ->Ydy s ev ->
evaluate(dispatcher,Ya0 s(n2w 59))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&LF&LH).
assert(Route:exists cost,Ygc(n2w 59)dispatcher=Some(cost,Some(Yld(strlit "op_extcodesize"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_extcodesize")=Some([],(Yh guestFn_op_extcodesize,One)))by(vm_compute;reflexivity).
pose proof(YUK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
refine(QB6.YkjF s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(n2w 59))))in*.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
pose proof(proj1(proj2 LF))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k s D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall(x:S)c,Ya x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x(panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)])=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;unfold Ya in C;cbn[eval extra.OPT_MMAP];rewrite C;
destruct Which0 as[->| ->];eexists;(split;[reflexivity|vm_compute;discriminate]). }
destruct size_checks as(_&Cc&Ka&Kc);destruct size_meter_checks as(Ct&Fee).
change(gas_drop h y ev).
exact(light_ext_drop input ctxt s0 k _ _ YBo size_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct Cc Ka Kc Fee size_charge_shape Amount Order Site Bh Floor U P Body Time Al).
Qed.
End QdYk.

Module QdYl.
Import QbGO.







Import QbEs QaV Qiq QfM Qax Qcz Q9G QbEx QajU Qpa Q0Z QJs QjR QD8 QbEq Qbj QbHP Qe8 Qpm QbHV QbHO QbCr QbHW.

Import QbHQ.

Import QbHK Qau QcNY QcNZ QcNW Qx6 QpW QdH Qlc Qi7 QdB QbSD Qh2 QcNa QcNb QcNc Q7t Qav Qba0 QZq Q8s Qo2 Qng QbNG Qao Qbw.


Import QbSI QbSJ QbEK QSX QOl QcNd QcNe Q1p QGL Q3y QUG QWR Qfb Qd3 QcNX Qid Qkz QS8 Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf.
Import QcNf Q7c Q52 Qw1 QkR Qcnz QbHU QMa Qxf Qgn Qsg QdDr QSv QPC QPX QXj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fits_nil {F}(s:state 64 F):fits[]s.
Proof. intros x i Q;discriminate Q. Qed.
Example YjvN:Y78(strlit "add_sat")(List.map(erange 6[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))])
[panLang.Op asm.Add[panLang.Var Local(strlit "acc");panLang.Const(n2w 100);Panop Mul[panLang.Const(n2w 3);panLang.Var Local(strlit "w")]];
panLang.RField 0(panLang.Var Local(strlit "x"))])=Some(200,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
kept s u ev/\locals u=locals s|+ (key,w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Rt;assert(Fl:Yaf r)by(destruct r as[[]|];cbn in*;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:kept s z ev).
{ intros i I;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yijg ev i Fr I). }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVm body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[|destruct Rt].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma reader_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
kept s u ev/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last/\
(forall env i,fits env s ->Y78 f(List.map(erange 6 env)es)=Some i ->exists n,w=ValWord n/\Yjty n i).
Proof.
intros Ar Mst Site Bs E Rt;assert(Fl:Yaf r)by(destruct r as[[]|];cbn in*;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\kept s y ev).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx(B&P);split;[exact(YiAv o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|intros i I;unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact(P i I)]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs(fun _ _=>eq_refl))Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- exists(set_var key v(set_locals(locals s)z)),last,v.
refine(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YRU o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail(conj Ft _))))))).
intros env i Fit R;destruct Entry as(vs&A&L&_);exact(Yju8 s z f es vs bd ls rt v env i Ms Fit A L Body R).
- destruct Rt.
Qed.

Theorem bindings_returned {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
mapped h ->Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->returned r ->
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
kept h u ev/\Ya u(strlit "addr")(ev+n2w 240)%w/\(Ya u(strlit "acc")c/\exists k,Ya u(strlit "cost")k/\100<=w2n k) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Bh Run Rt;assert(Good:Yaf r)by(destruct r as[[]|];cbn in*;tauto).
set(Post:=fun t:state 64 F=>exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
kept h u ev/\Ya u(strlit "addr")(ev+n2w 240)%w/\(Ya u(strlit "acc")c/\exists k,Ya u(strlit "cost")k/\100<=w2n k) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame(u&last&c&A&M&I&Ptr&D&C&E&Eq).
exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(pop_returned _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Rt)
as(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1).
apply(Back _ _ F1).
destruct(Yiji _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(kept_trans _ _ _ _ P1 P2)as K_;clear P2;rename K_ into P2.
destruct(pop_returned _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Rt)
as(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3).
apply(Back _ _ F3).
pose proof(kept_trans _ _ _ _ P2 P3)as K_;clear P3;rename K_ into P3.
destruct(pop_returned _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Rt)
as(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4).
apply(Back _ _ F4).
pose proof(kept_trans _ _ _ _ P3 P4)as K_;clear P4;rename K_ into P4.
destruct(pop_returned _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Rt)
as(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5).
apply(Back _ _ F5).
pose proof(kept_trans _ _ _ _ P4 P5)as K_;clear P5;rename K_ into P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Rt)
as(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6&N6).
apply(Back _ _ F6).
pose proof(kept_trans _ _ _ _ P5 P6)as K_;clear P6;rename K_ into P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Rt)
as(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7&N7).
destruct(N7[](0,576460752303423487)(fits_nil _)eq_refl)as(n7&E7&Rg7).
apply(Back _ _ F7).
pose proof(kept_trans _ _ _ _ P6 P7)as K_;clear P7;rename K_ into P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Rt)
as(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8&N8).
apply(Back _ _ F8).
pose proof(kept_trans _ _ _ _ P7 P8)as K_;clear P8;rename K_ into P8.
assert(Ar9:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "access_gas_cost")_ _ r Ar9 Ms S8 B8 R8 Rt)
as(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9&N9).
destruct(N9[](100,3000)(fits_nil _)eq_refl)as(c9&E9&Rg9);subst v9.
apply(Back _ _ F9).
pose proof(kept_trans _ _ _ _ P8 P9)as K_;clear P9;rename K_ into P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Rt)
as(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10&N10).
assert(Fit10:fits[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))]u9).
{ intros x i Q;cbn[look]in Q;destruct(bool_decide _)eqn:Qa in Q.
- injection Q as<-;apply bool_decide_spec in Qa;subst x;exists c9;split;[|exact Rg9].
unfold Ya;rewrite L9,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
- destruct(bool_decide _)eqn:Qw in Q;[|discriminate Q].
injection Q as<-;apply bool_decide_spec in Qw;subst x;exists n7;split;[|exact Rg7].
unfold Ya;rewrite L9,L8,L7;repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|?];[first[rewrite E7;reflexivity|exfalso;revert Eq;vm_compute;discriminate]|]).
exfalso;lazymatch goal with N:?k<>?k|-_=>exact(N eq_refl)end. }
pose proof(N10 _(200,18446744073709551615)Fit10 YjvN)as(n10&E10&Rg10).
apply(Back _ _ F10).
pose proof(kept_trans _ _ _ _ P9 P10)as K_;clear P10;rename K_ into P10.
exists u10,l10,c9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
split;[|exists n10;split;[unfold Ya;rewrite L10,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[rewrite E10;reflexivity|exfalso;exact(No eq_refl)]|
destruct Rg10 as(Rg10&_);cbn[fst]in Rg10;lia]].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.

Theorem charge_returned input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->returned r ->lower<=clock t ->Ydy h ev ->
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Y8 u/\
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\
(spendable u ev+100<=spendable h ev/\YhB h u ev rec) /\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Bh U P Run0 Rt Low Al;assert(Good:Yaf r)by(destruct r as[[]|];cbn in*;tauto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Mh:YhB h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
assert(Fee:Yef(effect_function YtO 2)Ye8=true)by(vm_compute;reflexivity).
destruct(bindings_returned h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Bh Run0 Rt)
as(u3&l3&c&S3&M3&B3&Ptr3&A3& (C3&amt&Amt&Pos) &R3&F3).
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
pose proof(YpN h h u3 ev rec Mh(proj1(proj1 I3))(Yj0J _ _ _ Ptr3))as G3.
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exfalso;destruct o as[| | | |v0|? ?|?];try destruct Rt;exact(charge_never_returns _ _ _ _ E). }
pose proof(YF7 h u3 u4 ev rec G3(YC9 Ye8 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
destruct(YiBM u3 u4 h ev rec Ye8 2 None msg ev 112(or_introl(conj eq_refl eq_refl))Cc M3 Fr Gap I3 E Logic.I(Ptr3 112 ltac:(tauto)))as(I4&_).
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiBQ u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
pose proof(YpN h u4 u5 ev rec G4(proj1(proj1 I5))(fun i I=>High5 i ltac:(lia)))as G5.
pose proof(charge_call_exact(panLang.Var Local(strlit "cost"))amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Amt E)as Exact.
assert(Drop:spendable u5 ev+100<=spendable h ev).
{ rewrite(YML u4 u5 ev(High5 64 ltac:(lia))(High5 192 ltac:(lia)));pose proof(proj2 G3);lia. }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(conj Drop G5)(conj A5(conj R5 F3))))))).
Qed.

Theorem lookup_returned input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->
Yaj bs tx ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->returned r ->lower<=clock t ->Ydy h ev ->
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h YzO u/\mapped u/\qbb h ev rec u/\spendable u ev+100<=spendable h ev/\Ydy u ev/\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start fb Root Order Bh Sponge U P Run Rt Low Al;assert(Good:Yaf r)by(destruct r as[[]|];cbn in*;tauto).
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(charge_returned input ctxt s0 k YxD h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Root Bh U P Run Rt Low Al)as(Warm&x&last&a1&b1&S&M&Ba&Bx& (Dropx&Ptrx) &Addr&Rx&F).
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiBS start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ev 112(or_introl(conj eq_refl eq_refl))
C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&_).
pose proof(YRU h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YRU h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Yn _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&_).
pose proof(YiBT input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Gu:YhB x u ev rec).
{ set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yc9 dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start dx C Inside)as(amount&Arg&Small).
pose proof(YZu start x ev rec Ms Fr Gap dx y amount rv Inside M(conj(proj1 Ptrx)(N.le_refl _))
(proj1(proj1(proj1(proj2 Bx))))(proj2(proj1(proj2 Bx)))Ba Arg Small Eval)as Gy.
pose proof(YmL x y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpN x u5 u ev rec G5(proj1(proj1(YgV h z u ev rec eq_refl Iz)))_).
intros i I;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)
(conj(YgV h z u ev rec eq_refl Iz)(conj(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 100) (proj2 Gu))Dropx)(conj(proj2(proj1 Gu))(conj Tail(eq_trans F Ft))))))).
Qed.

Import QB6.
Theorem YlGq input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->
Yay s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->Yd8 s ->
YRf s ev rec ->Ydy s ev ->
forall z rv,evaluate(dispatcher,Ya0 s(n2w 60))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Route:exists cost,Ygc(n2w 60)dispatcher=Some(cost,Some(Yld(strlit "op_extcodecopy"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_extcodecopy")=Some([],(Yh guestFn_op_extcodecopy,One)))by(vm_compute;reflexivity).
pose proof(YUK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(n2w 60))))in*.
assert(E:Yl h=Yl s)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k s D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;reflexivity. }
intros z rv Disp;refine(YkjF s z _ _ _ rv ev Route Fn M _ Disp);intros v y Body.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Run Body)).
change(spendable y ev+100<=spendable h ev).
destruct(lookup_returned input ctxt s0 k h y _ lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Order Bh Floor U P Body Logic.I Time Al)as(Warm&Code&x&last&Visit&Mx&Ix&Dx&Lx&Tail&Frame).
assert(Q:qbb x ev rec x)by(destruct Ix as((Sx&_) &Bx);exact(conj(conj Sx(fun _ _=>eq_refl))Bx)).
pose proof(Yj0R x last x ev rec _ Mx Fr Gap Q(conj(conj(proj1(proj1 Ix))Lx)(N.le_refl _))
(Y6N s ev rec M Fr Gap St Pb Ready h E(Y8g h ev(proj1 Mh)Warm Code)x Visit)
Tail Logic.I)as(_&Le).
change(spendable(Yl y)ev+100<=spendable h ev);rewrite Frame;change(spendable last ev+100<=spendable h ev);lia.
Qed.
End QdYl.

Module QdYm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY QkN QxX Q2p Qnp Qdg QbPQ QyA Qj8 Qb3 QEm QaJ Qep Qc4 QaX Qbe QbF Qap Qb4 Qak QbI Qa4 QQ QN3 QE0 QbP Qbm QaE QCi QCZ QJ Qju Q4W QUl QN QG Qat Qba Qgn Qlx Qav.
Import SourceSemantics.
Import QiN QCm QCp QBR Qcn Qde Q3r Qx9 QOR QTI QdDq QfY QWY QbSO Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff Qi7 QiR QnH QUl QbU Qa3 Qbm QdQ Qi3 QaO Qjq QaL Qac QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz Qam Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ.

Import Qwk QadF Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QaF Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe.

Import Qnr QaJ QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import Ast HostMemory.
Import Qbr6 QbrU QbXI QgA QjT Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Import panSem.
Import Qxq Qit Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import alignment.
Import SourceSemantics.
Import QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.

Import Qn2.
Import QnY BBPc Q6Y QpS QnH QQT Q1q QpI QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu Q60 QPI QPC QPX QdDs Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QPI Qep QCm QCp QBR.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPC QSv QXa QdDv QPI QSS QPX QWC QEm Q4W QbI QbY Qh7 Qqi Qju Qjv Qi8 QTw Q2p QWt QbS Qat QaE Qqo QSZ QXc QCa QdN9 QdNA QJu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdYj QB6 QdYk QdYl QPX Qcny Qcnz.
Definition read_rule start lower byte:=forall head x y j pc b,YkjG start lower byte head x y j pc b ->charged_call start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte Yfw ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start YA en ->
w2n b=byte ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yay en ev rec ->Yad a ev ->Yad en ev ->
YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->Ydy en ev ->Yd8 en ->
Ydw en u ev rec/\
forall z rv,evaluate(dispatcher,Ya0 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Al:forall ev rec,Yay x ev rec ->Ydy en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(YqA x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,Yay x ev rec ->Yad x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start YA en ->evaluate(YA,en)=(None,u) ->
clock y<=clock u ->Yay x ev rec ->YH ev ->w2n rec+104<=w2n ev ->
Ydw en u ev rec/\
forall z rv,evaluate(dispatcher,Ya0 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YXX input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yer x en ev rec eq_refl Live)
(Yer x en ev rec eq_refl Live)(Yen x en ev eq_refl(Buf ev rec Live))
(Yen x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_account_debits input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YS0[60;59]start lower ->
read_rule start lower 49/\read_rule start lower 63/\read_rule start lower 59.
Proof.
intros D start U P Warm Core.
assert(Go:forall op,(op=ReadBalance \/op=ReadHash) ->forall byte,(byte=49 \/byte=63) ->List.In byte Yfw ->
n2w byte=YRg op ->read_rule start lower byte).
{ intros op Which byte Acc In Code.
refine(range_ready_debit input ctxt s0 k lower byte YRf D In ltac:(lia)
(YiBB _ _ _ Warm(YiBC _ _ _ Core)Acc)_).
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte,Code in*.
pose proof(Yj07 a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yijm op input ctxt s0 k lower en u ev rec D U P Site Which Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YlGo op input ctxt s0 k lower en u ev rec z rv D U P Site Which Fetch Run Low Se Pe Fr Gap He Al Disp). }
split;[apply(Go ReadBalance);first[reflexivity|now left|now right|cbn;tauto]|
split;[apply(Go ReadHash);first[reflexivity|now left|now right|cbn;tauto]|]].
refine(range_ready_debit input ctxt s0 k lower 59 YRf D _ ltac:(lia)
(YiBD[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl)))_);[unfold Yfw;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
pose proof(Yj07 a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(Yj0H input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(YlGp input ctxt s0 k lower en u ev rec z rv D U P Site Fetch Run Low Se Pe Fr Gap He Al Disp).
Qed.

Theorem range_extcopy_debit input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YS0[60;59]start lower ->read_rule start lower 60.
Proof.
intros D start U P Warm Core.
refine(range_ready_debit input ctxt s0 k lower 60 YRf D _ _
(YiBD[60;59]_ _ 60 Warm Core(or_introl eq_refl))_);[unfold Yfw;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al Ready.
unfold w2w in*;rewrite Byte in*.
split.
- exact(proj1(Yj0S input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(Yj07 a en ev rec Frame Sa Pa Fr Gap Head)Al)).
- exact(YlGq input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(Yj07 a en ev rec Frame Sa Pa Fr Gap Head)Al).
Qed.

Theorem YlGr input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yjw1 start cut ->reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->cut+1<clock y ->
YbR start x ->YlJ x ->Yft x n ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
List.In(w2n b) [49;63;59;60] ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(exists m,Yft y m/\m+100<=n) \/QdYW.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct(YWw start x(proj1 M)At)as(head&Top&Past).
refine(YlGn input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(Yuc(dec_clock x)b \/YtV(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Case':Yuc en b \/YtV en b)by exact Short.
destruct(YgFv en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjuR en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
pose proof Light as(_&_&_&_&_&_&Core).
destruct(range_account_debits input ctxt s0 k(cut+1)D U P Warm Core)as(Bal&Hash&Size).
pose proof(range_extcopy_debit input ctxt s0 k(cut+1)D U P Warm Core)as Copy.
cbn[List.In]in In;destruct In as[H|[H|[H|[H|[]]]]].
- refine(Bal head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Hash head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Size head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Copy head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdYm.

Module QdYn.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->YlM u ->
source_work YI YV(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y0b root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Yb7 rate root start YV terminal.
Hypothesis Done:forall s t,reached root start YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV(dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yft s n ->P s p ->has_heap s ->reached root start Yca s ->mapped s ->
evaluate(Yca,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yca s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlM x ->has_heap x ->evaluate(Yca,x)=(r,t) ->source_work YI Yca x=Some h ->
h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YlM s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root start YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yca u=Some h ->evaluate(Yca,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9p _ _ _ B)]).
assert(Next:reached root start Yca u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlM u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p')) (dear*(p))j(rate*room s) (rate*room u) (owed rate r t)h terminal Less);[|exact Sum].
destruct Pay as[(Le&K)|[Le|(Le&K)]].
+assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)];
change(While Yar YV)with Yca in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yft s n/\n<=cap/\P s p/\p<=tokens) ->
Yb7 rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yca(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yca _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yca(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YQQ s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Yca _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdYn.

Module QdYo.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl QdYZ QdYh QdYi QdYn QdYm.
Definition YlGs root(start:S)rate cheap:=forall s t k,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60] /\~YbS s t k/\YEe s t b j/\k<=139+j) \/YbS s t k).


Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwH(set_clock(k+3)s0)1 ->Y0b QG.entry_call start ->
YlGs QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+YVN<=cheap ->
YQS QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=dear*32+rate*room s) ->
ledger_rounds QG.entry_call start Y0E cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YJr s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YV(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtH 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtE).
assert(Run':evaluate(YV,dec_clock x)=(None,y))by(rewrite Dx;apply YNz;[exact Run|discriminate]).
assert(On:Yao Yar x=true)by(apply YUL;[exact Act|lia]).
assert(On':Yao Yar y=true)by(apply YUL;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yca x)by(rewrite Up;exact(YjtL 3 _ _ _ _ At)).
destruct(YWw _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwI _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YS3 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YS3 y t i eq_refl eq_refl)).
destruct(YaN YI YV(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkE input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YD8 x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGB _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkF 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YHZ _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Yhd s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymq(set_clock(k+3)s0)x Yca(1+1)Mu(Qau.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLC;exact Pc|].
rewrite Dx;change(Ybm(Ya5(more 3(dec_clock s)))pc)with(more 3(Ybm(Ya5(dec_clock s))pc));rewrite YLC;exact Fetch. }
pose proof(YkkB input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Y0E t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm(Back _(YjE _ x y l Bank Stay Fx)))|lia].
- pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Y0E t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/p'+98<=c+64*N.of_nat l+32 \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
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
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGr input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;lia].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlGm(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;first[left;lia|right;split;[lia|exact Mid]]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold YuY in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm3(Back _(YjE _ x y l Bank Stay Fx)))|right;first[left;lia|right;split;[lia|exact Mid]]].
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(Ykkh input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;first[left;lia|right;split;[lia|exact Mid]]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;first[left;lia|right;split;[lia|exact Mid]]].
+apply Cheap.
assert(Poor':YkjD(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ywj x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YklB input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(YlGW input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;first[left;lia|right;split;[lia|exact Mid]]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;first[left;lia|right;split;[lia|exact Mid]]].
+exists(m+64*N.of_nat l+0);split;[|right;first[left;lia|right;split;[lia|exact Mid]]].
exists m,l,0;refine(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdYo.

Module QdYp.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e Qba.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->YlM u ->
source_work YI YV(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p/\k+rate*room u<=cheap+rate*room s) \/((p'+98<=p/\exists m,Yft u m/\m+98<=n) \/ (p'+5<=p/\k+rate*room u<=dear*5+rate*room s)) \/(p'+32<=p/\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:Y0b root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Yb7 rate root start YV terminal.
Hypothesis Done:forall s t,reached root start YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yft s n ->P s p ->has_heap s ->reached root start Yca s ->mapped s ->
evaluate(Yca,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yca s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlM x ->has_heap x ->evaluate(Yca,x)=(r,t) ->source_work YI Yca x=Some h ->
h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(YlM s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A&B);split;[lia|exact B]].
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root start YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite<-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yca u=Some h ->evaluate(Yca,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9p _ _ _ B)]).
assert(Next:reached root start Yca u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlM u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &Pp&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum&Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s ->4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m(dear*p') (dear*p)j(rate*room s) (rate*room u) (owed rate r t)h terminal Less A Sum). }
destruct Pay as[(Le&K)|[[(Le&m' &Pm' &Dm)|(Le&K)]|(Le&K)]].
+apply Step;assert(dear*(p')<=dear*(p))by(apply N.mul_le_mono_l;lia);lia.
+pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(YJr u _ _ Pm Pm')as<-.
pose proof(N.mul_le_mono_l _ _(4+cheap)Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
+apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[lia|exact Ha]. }
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)];
change(While Yar YV)with Yca in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yft s n/\n<=cap/\P s p/\p<=tokens) ->
Yb7 rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n&p&Pot&Hn&Pp&Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens))by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Yca(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yca _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in*.
assert(Rx:reached root start(Seq Yca(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YQQ s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Yca _ x))M L Good I)as(A&G).
split;[lia|exact G].
Qed.
End Ledger.
End QdYp.

Module QdYq.
Import Qeb QbQ QaQ QcC QeT QaH Qaq Qfj Qdp QfK Qgf Qgb Qg0 Qdj Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt QfB Qfl Qaw QvH Qno Qb2 Qah Qve Qfk QaY QiB Qcw QzI Qdn QaW QeK Qbf Q0d QLu Qaf QdI Qu0 QcI QbD QgB QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QlN QaAE QaI QS6 QgD Qbt Qbj Qoh QaA Qa5 QuD QSK QeP Q25 Q7w Qr2 QjI Qb9 Qnw QzW Qbb Qg6 Qbd QM8 Qait QcF Qcv Qau Qdy QaM Qais QfQ QcB Qao Qcq QMI QdF Qgm Qkc Qf7 Qgg.

Import QQl QaT Qa9 Qj0 Qbk Qdv Qjb Qnd Qh8 QVR.


Import QaV Qgo QfD Qg5 QgX.
Import QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qf2 QbE QbH QfC Qay Qa1 QbC Qdb Qfs Qf1 Qdi QeB Qbx Qa7 QbN QcT Qey Qd2 Qbl QdS Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qca QeR Qes Qf3 QaC QbA Qdc QFL Qcl QCb QbG.

Import QcW Qfi QlS Qbp Qb1z Qu4 QbL Qfd Qqd QpC Qgl Qba QwW QBz Qmd QiG QaK Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qe5 Qx7 Qkl QnE Qq7 QcD QBN Qk4 Qbi QeJ Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QbI QCg Qqa QtD QEr QDF QCq QbZ Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk QBp QkG QGT QjE Qf5 QoU Qk5 QEN QbU Qpa QEa Qbw QDq QRZ Qadb QUT QpK Qadc QHk Qacx Qte Qacy QfL.

Import QwP.


Import QOs Qaij QUm QnT QMe QiL QWF.

Import QhZ QfZ.

Import QiM.

Import Qsm Qaam Qacu Qun Qail Qaid Qaih Qaic QIl QPZ Qcs.

Import QFb QYc QOg QAn Qxj QBs Qx1.

Import QSJ Q7m Q5P Qf8 QYN QiW Q7J Q8k QYU Q6i Q7K Q1c QXy.


Import QO4 Q8I Q7L Q8N Q8Y Q9c QaiZ Qaj3 Qaib QCJ QaR QP1 QoA Qmy Qio QiH Qaii Q9Q QmS Qb9F Qb9G QR1 QsN QPD Q47 QaD QaO QbJ QgT QdT Qdd Qlf QgV QgS QfW QlC Qml Qmm QlE Qih Qjn QiO QhN Qmj Qib Qdo QlV Qms Qku QlO Qmu Qmv Ql0 QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV.


Import QAK Qub QDp QbK.

Import QDD QDE QDL QDc Qcb QDd QaVe QaY8 QqF Qq2 QpH QwX Qxt QaY9.

Import QMy QOd QwZ.

Import QajB Qb9H QVn QZA Qb9K QacH.

Import Qaiu Qaix Qb9I Qb9E Qb9J.

Import QBb QsS Qfo Qxo QzF Qc5 QHj Q2Q Q1w.

Import QacR.

Import Qb9L QOh.

Import Qdk Qyp Qaj8 QJ8.

Import QeS QnF Qim.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QdU Qhu Qm3.

Import Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY QcX Qn3 Ql8 Qjm.

Import Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QiY QfM Qsh QbX Qbu.

Import Qqh Qor QqD.

Import QvE QMm Qft QyH QqZ Qql QFN Ql3 QfO Qow.

Import Qdt QfG Qoe Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QfU QsB QQB Q5j Q4S Qgv.

Import QaCn QeX Qlw Q59 QiZ QzA Qn8 QB7 Qb9U Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QyE QaAk QVT QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG QLe QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Quy Qb9T Q1A Q58 QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 QbA6 Qkm QfN QiP QoN QN2 QbY QsJ QDa QEk QGK QHT QdL Qd4 Qqm QdQ Qi3 Qjq Qep QkF QdB Qlu QeZ Qf4 QeV QjR Qkr QkD Qhz QhL QeY Qkf Qj7 QkW QiV Qnr QlJ QQC QSo.

Import QwY QUU QU7 QSy QVb QSp Qro QAC QA5 QtM Qi8 Qjv Qqi Qd9 QPs Qqx QpU QBl Qad4 QGi QwG Q5f QRN QEo Qoy QxW QV9 QVu QIu QI8.


Import Qae6.


Import Qgy Qd3 QgA QkM QeN QR3 QPM Qet Q0Z Qu1 Qjd QCd Qo2 Qel Qng Qd8 QUX QJs QyK Qh2 Qx6 Qi7 QD8 QDe QlH Qfb QJa QJe QII QK3 QqB QKy Qaqc QHS.

Import Qh7 QXS Q0Q Q1a Qaqd QGQ Qzm QVx Qd5.

Import QbCv QbCw Q5t Q50 QbD8 Qiw QbD7 QbCy QbD6 QbCx QbAJ Qhw Qm6 Qa2.

Import QbDA Qiu QqG QU8 QbDF QbDJ QbDL Q0y.

Import QbDK QFZ Qa62 Qpm QbDI Qrj.


Import Qon Qkd Qe8 QhP Q7S QDW QbDM QbDC.

Import MessageFields Qlc QN6 Qk1.
Import QbDN QRT Qjs Qwe QbDO QjP QDx QbA9 QN4 QBo.

Import Qrb QwR Qce QnO QBk.

Import QNm Qkn QJp QLg QkA Qcz QcO Qcm QO6 QCs Qym QqE QJg Qtn QbAA Qaql.

Import QFh QkN QAf QjZ QbDP Qzg QbDQ QaiI QQN Qj3 QadS Qb3z QbDS Qsk QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG QbBO QbDW QbEO QbEM QWI QbDX QbEP QnH Qps QbEQ QD5 QQ1 QDS QXd Qyl QAM Qy3 QxX Q3k QUL QIg Qpd QiN QJN QYE.

Import QgF QSN.

Import QPb QKI QbDa Q4m QIi Q5m QTS QbDb QSk Qnt QTL QCi Qnz QE0 QCZ QiR.

Import QTj QpA QbEL Qpz QUM.

Import QMT QO1.



Import Qcy Qh9 QuA QW4 QDk.

Import QlL QNg QmD Qda Qmr Qkh QkS QNf Qb7 QbAw QbAv QOa.


Import QMS Qnc.


Import QAe QkY.


Import Qwg.

Import QxO QEW QxI.






Import QbEN QoB QLR.



Import QxQ Qa9c QlW QaKt Q2y Qa7b QC2.



Import QT3 Q3O.


Import Qvg.

Import Qph Qpe QLa QK5 QpJ Qxp QLT QmA Qky QLN.



Import Qcx QCI Qpt Qrg Qji QSx QjB QdO QqN QnV Qd1 QNZ QhB.



Import Qa9S Qa9T.


Import QDT Qa9V Qa9W Qa9X Qa9Y.

Import QpO QLD Q57 Qy8 QvX Qm0 QJB.

Import QUs Qt7 QQu Q2t QBX Qa61 Q5L QBW QBu.


Import QbES QJd QbET QVy QbEU QXU QbEV QbEW.

Import Qg7 QQ4 QFs.

Import Qwk QadF Qxa Q7F Qjp Qrs QbCO QbCN QCY QbCQ QRl QbCS QRi QbCR QdP QadE QbCV Q6j.

Import QbCW.



Import QbCP QVd QxS QaFW QQ8 Qsg.

Import Qyg QbCb Qa8v QnL QbCe QbCM QN3 QbCf QbCg QbCd Q7E QMU Q4w Q6l QbCl QbCp QP7 Qc2 QGw.


Import Qar0 Q5Q QbCk QQx QjC QjJ Qis Qcn QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 Qr6 Qi2 QGe QIC QIK QoR QIf Qwb.

Import Qck QcP Qr7 QQe QpG Qix QQI Qdh QkB QDO Qeu QfF Qnm Qqc QBF QlQ Qde QrV.


Import QbBn QbBq QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 QOU QbC0 QbC2 QbC4 QbC5 QbC6 QbC3 QbC7 QbCI QbC9 Qo0 Q8H QbC8 Ql4 QbCA QbCD QM7 QQO QjD QbCF QbCq.



Import QqP QbBo.

Import QbCr QbCs QbCt QbCu QUy.



Import Qk2 QqA QIT QFQ Qmg Qp8 QLz QnN Qzn QpB Qqb QtC Qt3 Qqt QoW QcV QbS.






Import Qhq Qig.

Import QX0 Qnu QQt QFo.

Import QX3 QYn Q1G QTJ QTe.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a.

Import QYO Qvf Qfa Qwr.

Import QGE Qta.


Import QFt QGd QjQ Qye QF9 QFR.

Import QGx QIs QzB Qxi.

Import QqR.


Import QwJ QDY QjH Q0s QMH QLE Q2P Q3q Q4a Q3T QZ4 Q4l Q2e QYC Qy0 QLI Qf0 Qb9y.

Import QbA1 Qll Qsx QKD QPe Qb9h QbA2 Q2f.


Import QgO QiX.


Import Qn6 QbA8 QRG.







Import QbAB QkT.

Import QbAO QbAN.

Import QOK QwI Qmk.

Import Qgs.




Import QoT QyD.

Import QO0 QKT Qsp Qxy QaCj.

Import QaBh Qxe QbEX QSs Q1X QR4 QRt QSd QSe Qys QLq QPj QRX QSI QsT QSf QTf QlP QJn QTb QQc QIX QKe QTq QTi QTc QSV Qkk QHQ QVG QVH QTE QV2 QWm QWb QoX.

Import QW9 QV3 QW0 Ql2 QabT QXI Q3h QabZ Qabd Qaba.



Import Qacq QadB QadC QadD QUx QaAD QVC Qaqx QXx QuC QbBw QbBb QaMi QbCU.



Import QdE QhQ Qb49 Qb4A.

Import QiD Qb7X QbEt QbEu QbEv QQT.

Import QgN QI2 Qmp QPY Q1W QvI QacJ QaZX Q8M QwM QaEy Qfc QaqR QaqS QU6 QVF Qiy Ql9 QKL QL9 Quj QgH QPK.

Import Q1l Qjy QbEw QdK.




Import Q2G.





























Import QadX QaMh QadW QadY Q9G Qadl QAh QXn QEs QFc Q2H Qadj Q5l Qadp QYd Qadq QBJ QajI QajN QVk QajR QG8 Q8Z QajV QHR Q8D QajE.









Import QLf Q8j QajW QajX Qiz Qajn.

Import QbF1 QAX.


Import QO5 QbF2 Qqj QbGi QbGj QbGk QbGn QQH QbGo QbGp QbGg QbGq QbGu QbGx QbGX QbH2 QiE Qus QbH3 QbH4 Qid QGt Qb9a QbH5 QbH6 QakQ QbHI.



Import QsK QoV QiS Qzt Qvk.

Import QNk QvU.


Import Qr4 QjW QV7.



Import Qad5.


Import QVw QbEr.

Import QakH Qa56 QNd Qa55 Qa53 Qc7 QQi.



Import QbEs QRR Q2u Q2I.








Import QadZ Qadk Qada.

Import QajT QWc QVB QajU.


Import QbHJ.


Import Qaia.


Import Qaan Qaiv Qaiw Qaj1 Qaj4.


Import Qx8 QayT Q8O Qawt QT7.

Import QbHL QbHM QbHN.


Import Q0R QDf Q3y Q7t Qa8.

Import Q8J QbRF Quo QL3 Qef QVg Q5v QA1 QbgK QbNG QpW Qb3 QbM QbEK QSX QOl QcNU Q1p QGL Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 QaL Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 QY Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W QVE QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QwN.
Import Q3H BBCopy.
Import Qeo Qbg QhY QjA Qar QT QU QZ Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qjl Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae QIQ QWR.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QVN QWf QOl Q3y QSX Qrf Qtq QsA Qtg Qtp Qtu QsY Qsf Qtk QoP Qtj Qn2 Qtt QjL Qnp.

Import Qar.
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




Import QlT Qo3 Qlx Qme Qrn QoC QrK Qi4 Qga QiF QfY Qse Qok Qdg Qi5 Qju Qhl Qne QcL Qcd Qkv Qtd QoI.

Import SourceSemantics Parameters.
Import Qjk QkR.
Import QnY BBPc Q6Y Q60 QpS Qx9 Q1q QuP QpI Qil Qjj Q7c Qw1.
Import QcNc QcNV Q52 Q7Y.

Import Qcny QbHU QMa Qxf QdDr QSv QPC QPX QXj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QYK.
Lemma YlGt {F}(en z:state 64 F)op f p rv ev:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(Ya0 en op)))=(Some(panSem.Return v),u) ->
spendable u ev+5<=spendable en ev) ->
evaluate(dispatcher,Ya0 en op)=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yk4 _ _ _ R(Ya0 en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT7 f p(Ya0 en op)z rv(proj1 M)(Yxk _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybi,Yj in*;rewrite Mem;exact Drop.
Qed.
Theorem YlGu input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->Ydy a ev ->
forall z rv,evaluate(dispatcher,Ya0 a(n2w 71))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable a ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Route:exists cost,Ygc(n2w 71)dispatcher=Some(cost,Some(Yld(strlit "op_selfbalance"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YUK _ _ a u _ _ _ Route Fn(reached_root _ _)Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(Ya0 a(n2w 71))))in*.
assert(E:Yl h=Yl a)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(I:qbb a ev rec h)by exact(YgV a a h ev rec E(conj(conj St(fun _ _=>eq_refl))Pb)).
assert(Mt:YhB a h ev rec)by exact(YmL a a h ev rec eq_refl(conj(conj St Al)(N.le_refl _))).
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
intros z0 rv0 Disp;refine(YlGt a z0 _ _ _ rv0 ev Route Fn M _ Disp);intros v0 t Body.
pose proof(Logic.I:returned(Some(panSem.Return v0)))as Flow.
change(evaluate(Yh guestFn_op_selfbalance,h)=(Some(panSem.Return v0),t))in Body.
set(Low2:=fun x:S=>qbb a ev rec x/\Ydy x ev/\spendable x ev+5<=spendable a ev).
refine(proj2(proj2(Yjvc YA a h t ev cm target _(fun x=>qbb a ev rec x/\YhB a x ev rec)Low2
At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj1(proj1 Q)))))_ _ _ _ _(conj I Mt)Body Flow))).
- intros x y Eq(Q&G);exact(conj(YgV a x y ev rec Eq Q)(YmL a x y ev rec(f_equal(@Yy _)Eq)G)).
- intros x y Eq(Q&L&D2);split;[exact(YgV a x y ev rec Eq Q)|].
change(Ydy(Yl y)ev/\spendable(Yl y)ev+5<=spendable a ev);rewrite Eq;exact(conj L D2).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &G)Phr Fl.
split;[|exact(YF7 a x y ev rec G(YC9 stmt x y ev rec fuel o' Meter Mx Fr Gap(proj1 G)Phr Fl))].
exact(conj(YMp x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(Ysl stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros stmt x y o' fuel Meter Check Mx((Bw&Buf) &L&D2)Phr Fl.
pose proof(YC9 stmt x y ev rec fuel o' Meter Mx Fr Gap(conj(proj1 Bw)L)Phr Fl)as((_&Ly) &Le).
split;[|split;[exact Ly|lia]].
exact(conj(YMp x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(Ysl stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros en z v Site(mid&Fee&Eq)Arg(Q&G)Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1(proj1 I))))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:YGd true en tx target).
{ destruct(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1(proj1 Q)))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yi3f input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)U P Get ltac:(lia)Fr Gap Live target Phase Arg Sp Bound Cap Q)as Qz.
assert(Den:spendable en ev+5<=spendable a ev).
{ assert(Paid:spendable mid ev+5<=spendable h ev).
{ pose proof(charge_call_exact(panLang.Const(n2w 5))(n2w 5)h mid ev Mh Fr(proj1(proj1(proj1(proj1 I))))eq_refl Fee)as X.
change(w2n(n2w 5:word 64))with 5 in X;lia. }
change(spendable(Yl en)ev+5<=spendable a ev);rewrite Eq;exact Paid. }
assert(Gz:YhB en z ev rec).
{ assert(Gn:YhB en en ev rec)by exact(conj(proj1 G)(N.le_refl _)).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply(YpN en en z ev rec Gn(proj1(proj1 Qz))).
intros i Ii;unfold Yj.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root Site)Live target Phase Arg Sp ltac:(rewrite Off;lia)ltac:(rewrite Off;lia)U P Get ltac:(lia)). }
exact(conj Qz(conj(proj2(proj1 Gz))(N.le_trans _ _ _(proj1(N.add_le_mono_r _ _ 5) (proj2 Gz))Den))).
Qed.
End QdYq.

Module QdYr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY QkN QxX Q2p Qnp Qdg QbPQ QyA Qj8 Qb3 QEm QaJ Qep Qc4 QaX Qbe QbF Qap Qb4 Qak QbI Qa4 QQ QN3 QE0 QbP Qbm QaE QCi QCZ QJ Qju Q4W QUl QN QG Qat Qba Qgn Qlx Qav.
Import SourceSemantics.
Import QiN QCm QCp QBR Qcn Qde Q3r Qx9 QOR QTI QdDq QfY QWY QbSO Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff Qi7 QiR QnH QUl QbU Qa3 Qbm QdQ Qi3 QaO Qjq QaL Qac QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz Qam Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ.

Import Qwk QadF Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QaF Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe.

Import Qnr QaJ QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import Ast HostMemory.
Import Qbr6 QbrU QbXI QgA QjT Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Import panSem.
Import Qxq Qit Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import alignment.
Import SourceSemantics.
Import QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.

Import Qn2.
Import QnY BBPc Q6Y QpS QnH QQT Q1q QpI QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu Q60 QPI QPC QPX QdDs Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QPI Qep QCm QCp QBR.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPC QSv QXa QdDv QPI QSS QPX QWC QEm Q4W QbI QbY Qh7 Qqi Qju Qjv Qi8 QTw Q2p QWt QbS Qat QaE Qqo QSZ QXc QCa QdN9 QdNA QJu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdYj QB6 QdYk QdYl QPX Qcny Qcnz QdYq QdYW Qef Quo.
Definition YlGv(start:S)(x y:S)pc(byte:word 8):=let en:=Ybm(Ya5(dec_clock x))pc in
forall u ev rec,reached QG.entry_call start YA en ->evaluate(YA,en)=(None,u) ->
clock y<=clock u ->mapped en ->Yay x ev rec ->Yh4 en ev rec ->Yad en ev ->YH ev ->w2n rec+104<=w2n ev ->
Ydw en u ev rec/\
forall z rv,evaluate(dispatcher,Ya0 en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Theorem YlGw input ctxt s0 k(byte:word 8)(x y:S)credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5(dec_clock x))pc in
eval en Yaq=Some(ValWord(w2w byte)) ->
YbR start x ->YlJ x ->reached QG.entry_call start Yca x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yft x credit ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
YlGv start x y pc byte ->
(exists m,Yft y m/\m+5<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev&rec&tail&origin&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YeQ x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YV(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(YlR _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YnJ(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p&u&b&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YlR _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(Ya6 _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:Yh4 en ev rec).
{ refine(Ywj x en ev rec eq_refl(conj Live _)).
destruct Meter as(base&c& (_&a&r&A&_&L&_) &_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(Yen x en ev eq_refl Buf)Fr Gap)as((Next&Keep) &Ret).
destruct(proj1(Yer u y ev rec(f_equal(@Yy _)End)Next))as(Et&Rt&_).
assert(Obs:Yeb(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal(@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(YHZ(dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(YaoS(dec_clock x)y j(proj1 Mx)Run W)as(e&Event&_&_).
assert(Em:Ybh x)by exact(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+5<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(YD3(dec_clock x)y j q(proj1 Mx)Run W Event).
- destruct Event as(p1&z&rv&P1&F1&_&Body&Ez);pose proof(Ykv(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as<-.
left;change(spendable(Yl y)ev+5<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply YlGO;exact(YlGN(dec_clock x)y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:Yhd y ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
refine(YkjC(dec_clock x)y ev rec tail origin stack credit 5 Nest(conj E(conj R(QjZ.Yip x(dec_clock x)ev rec _ eq_refl Spill)))Et Rt Obs _(YQQ x(dec_clock x)credit eq_refl eq_refl Pot)).
change(spendable y ev+1+Yhd y ev rec+5<=spendable(dec_clock x)ev+1+Yhd(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Definition read_rule start lower byte:=forall head x y j pc b,YkjG start lower byte head x y j pc b ->YlGv start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte Yfw ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u(b:word 8)ev rec,Yl en=Yl a ->reached QG.entry_call start YA en ->
w2n b=byte ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yay en ev rec ->Yad a ev ->Yad en ev ->
YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->Ydy en ev ->Yd8 en ->
Ydw en u ev rec/\
forall z rv,evaluate(dispatcher,Ya0 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b(At&Past&On&Run&Next&Time&Bank&Meter&W&NC&Byte&Pc&Fetch&NE&NS).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Loop.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Al:forall ev rec,Yay x ev rec ->Ydy en ev).
{ intros ev rec((Ev&_) &_);destruct Meter as(base&c& (_&a&r&A&_&L&_) &_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;exact L. }
pose proof(proj1(YqA x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,Yay x ev rec ->Yad x ev).
{ intros ev rec((Ev&_) &_);destruct Bank as(a&r&tl&root&st&Lv&_&_&_&_&B&_).
pose proof(proj1(proj1 Lv))as E;unfold YF in*;rewrite E in Ev;injection Ev as<-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start YA en ->evaluate(YA,en)=(None,u) ->
clock y<=clock u ->Yay x ev rec ->YH ev ->w2n rec+104<=w2n ev ->
Ydw en u ev rec/\
forall z rv,evaluate(dispatcher,Ya0 en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(YXX input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(Yer x en ev rec eq_refl Live)
(Yer x en ev rec eq_refl Live)(Yen x en ev eq_refl(Buf ev rec Live))
(Yen x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_self_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
dispatch_ready 71 YiAq start lower ->read_rule start lower 71.
Proof.
intros D start U P Ready.
refine(range_ready_debit input ctxt s0 k lower 71 YiAq D _ _ Ready _);[unfold Yfw;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in*;rewrite Byte in*.
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&T).
split.
- exact(proj1(Yj0G input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap(Yfo a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(YfT bs tx msg fence first a en ev Frame T)Al)).
- exact(YlGu input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap(Yfo a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(YfT bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem YlGx input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yjw1 start cut ->reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->cut+1<clock y ->
YbR start x ->YlJ x ->Yft x n ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
List.In(w2n b) [71] ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(exists m,Yft y m/\m+5<=n) \/QdYW.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct(YWw start x(proj1 M)At)as(head&Top&Past).
refine(YlGw input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(Yuc(dec_clock x)b \/YtV(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Case':Yuc en b \/YtV en b)by exact Short.
destruct(YgFv en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjuR en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(L71&_).
refine(range_self_drop input ctxt s0 k(cut+1)D U P L71 head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdYr.

Module QdYs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.


Import QbHl QAT Qap Qh3 QvN.


Import QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq.

Import QJs Qj8 QgA Qfb Qeo QZ QFs.

Import extra.
Import panProps.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap Qh3 Qoo QdH Qa8 QCY Qe8 Qg7 QdW QJ QdP QhT Qa2 Qaz Qby Qae.
Import Qbw Qds Qip Qao QN QfU QaU QDT QcK Qgn Qab QFs QdDr QU QcH QsK Qii QdU Qig Qaw Qam QQ QaF QSv.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QPC.
 
Definition positive_range(i:option(N*N)):bool:=match i with Some(l,_)=>99<?l|None=>false end.
Definition is_nullary_charge f:=bool_decide(f=strlit "charge_gas").
 
Fixpoint no_return(p:prog 64):bool:=match p with
|Seq a b=>no_return a&&no_return b
|If _ a b=>no_return a&&no_return b
|Raise _ _=>true
|_=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(Yio _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+injection E as -> <-;exact(IHp1 A _ _ _ L).
+exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A&B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Section Paid.
Variable leaf:prog 64->bool.
Fixpoint must_pay(env:ranges)(p:prog 64):bool:=if leaf p then false else match p with
|panLang.Call(Some(None,None))f[e]=>is_nullary_charge f&&positive_range(erange 6 env e)
|Seq a b=>must_pay env a|| (no_return a&&must_pay(after env a)b)
|If _ a b=>must_pay env a&&must_pay env b
|Dec x _ e b=>must_pay(put env x(erange 6 env e))b
|DecCall x _ f args b=>must_pay(put env x(Y78 f(List.map(erange 6 env)args)))b
|_=>false end.

Definition returning_flow(r:option(result 64)):Prop:=match r with None=>True|Some(panSem.Return _)=>True|_=>False end.
Lemma returning_launch r:returning_flow r ->YaW r.
Proof. destruct r as[[| | | |v|tag ex|evt]|];cbn;tauto. Qed.

Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis move:forall o x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->YF x ev/\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,YeR leaf callee p=true ->lreach root start p x ->I o x ->
evaluate(p,x)=(r,y) ->YaW r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->
Yhx root start(I o)(DecCall k sh f args q)f args.




Theorem must_pay_sound p:forall env o x r y,YeR leaf callee p=true ->must_pay env p=true ->
lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+100<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[must_pay]in Pay;
lazymatch type of Pay with(if leaf ?q then _ else _)=true=>
destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[YeR]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as<- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as<- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as<- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(Yju3 env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(Yju6 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A&B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+injection Run as<- <-;apply orb_true_iff in Pay as[Pay|Pay].
*exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
*apply andb_true_iff in Pay as(Falls&_).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
*pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
*apply andb_true_iff in Pay as(_&Pay).
pose proof(IHp2 _ x u r y B Pay Right
(YjuA p1 env x u(path_mapped _ _ _ _ M(Yac _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A&B);apply andb_true_iff in Pay as(Pa&Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as<- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with(match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with(match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name&Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.ltb_lt in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as<- <-;contradiction]. }
destruct Args as(v&V);destruct(Yju6 6 env x Fit e _ R v V)as(amt& -> &Low&_);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+exfalso;exact(charge_never_returns _ _ _ _ Run).
+pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K&B).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as<- <-;contradiction].
destruct(_&&_)%bool eqn:Shape in Run;[|injection Run as<- <-;contradiction].
apply andb_true_iff in Shape as(A&C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as<- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _(DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(Y78 f(List.map(erange 6 env)args)))next)end.
{ refine(Yju3 env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(Yju8 x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+100<=spendable u ev)in Drop;change(spendable v ev+100<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
End Paid.
Theorem paid_body_drop {F}(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:
mapped h ->YH ev ->
(forall o site f args,callee f=true ->YN site f args ->
Yhx p h(YXN h ev rec o)site f args) ->
YeR Ysu callee p=true ->must_pay Ysu env p=true ->fits env h ->
Yh4 h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(must_pay_sound Ysu p h ev callee(YXN h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(YjuB h ev rec o x y Eq).
- intros o x W;exact(YjuC h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.QhT.YdiB p h(YXN h ev rec o)(YjuB h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QdYs.

Module QdYt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap QFs Qh3 QaU Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QdP QhT QN Qa2 Qaz Qby Qae.
Import list.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC QbHl QAT Qap Qh3 QvN QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq QJs Qj8 QgA Qfb Qeo QZ QFs Qgn QbHo QbHn QSv QPC.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QdYs.
Example storage_pay:must_pay Ysu[](Yh guestFn_op_tstore)=true/\
must_pay Ysu[](Yh guestFn_op_sload)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fits_none {F}(s:state 64 F):fits[]s.
Proof. intros x i L;discriminate L. Qed.

 
Theorem tstore_body_drop {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb v:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yh4 h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run.
refine(paid_body_drop YKl(Yh guestFn_op_tstore)[]h t ev rec v M Fr _ tstore_checked(proj1 storage_pay)(fits_none h)Live Run).
intro o.
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjuF _ h ev rec M Fr Gap o site f args _ Here).
unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjuG _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt q kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjuE h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
apply(YjuE h ev rec Fr Gap o x z W).
+exact(YfiL x z args b ls rt q(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt q
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QdYt.

Module QdYu.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import Parameters.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics Parameters.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPI QPC QSv QXa QdDv QPX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Import QdYm QdYt.
Lemma YlGy {F}(en z:state 64 F)op f p rv ev:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(Ya0 en op)))=(Some(panSem.Return v),u) ->
spendable u ev+100<=spendable en ev) ->
evaluate(dispatcher,Ya0 en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost&R)Fn M Pay Body.
destruct(Yk4 _ _ _ R(Ya0 en op)eq_refl)as(_&Eq&_);rewrite Eq in Body.
destruct(YaT7 f p(Ya0 en op)z rv(proj1 M)(Yxk _ _ Fn)Body)as(v&last&E&Mem&_).
pose proof(Pay v last E)as Drop.
unfold spendable,Ybi,Yj in*;rewrite Mem;exact Drop.
Qed.
Theorem range_transient_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
dispatch_ready 93 Yi24 start lower ->read_rule start lower 93.
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
refine(range_ready_debit input ctxt s0 k lower 93 Yi24 D _ ltac:(lia)Ready _);[unfold Yfw;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:Yi24 en ev rec).
{ destruct Fields as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(YQ2 a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@Yy _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
- rewrite(f_equal(@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(Yi25 input ctxt s0 k en ev rec D Site Tab)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&R&Before&After&J&Cap).
pose proof R as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k en D Site)as(block&kb&Lo&Kal&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k en _ _ D Site(reached_root _ _))as(b' &B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in*;rewrite Byte in*.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(YgGI en u ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(YlGy en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(Ya0 en(n2w 93))))in*.
pose proof(YhH en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n Yz)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v
Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
End QdYu.

Module QdYv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY QkN QxX Q2p Qnp Qdg QbPQ QyA Qj8 Qb3 QEm QaJ Qep Qc4 QaX Qbe QbF Qap Qb4 Qak QbI Qa4 QQ QN3 QE0 QbP Qbm QaE QCi QCZ QJ Qju Q4W QUl QN QG Qat Qba Qgn Qlx Qav.
Import SourceSemantics.
Import QiN QCm QCp QBR Qcn Qde Q3r Qx9 QOR QTI QdDq QfY QWY QbSO Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff Qi7 QiR QnH QUl QbU Qa3 Qbm QdQ Qi3 QaO Qjq QaL Qac QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz Qam Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ.

Import Qwk QadF Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QaF Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe.

Import Qnr QaJ QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import Ast HostMemory.
Import Qbr6 QbrU QbXI QgA QjT Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Import panSem.
Import Qxq Qit Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import alignment.
Import SourceSemantics.
Import QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.

Import Qn2.
Import QnY BBPc Q6Y QpS QnH QQT Q1q QpI QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu Q60 QPI QPC QPX QdDs Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QPI Qep QCm QCp QBR.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPC QSv QXa QdDv QPI QSS QPX QWC QEm Q4W QbI QbY Qh7 Qqi Qju Qjv Qi8 QTw Q2p QWt QbS Qat QaE Qqo QSZ QXc QCa QdN9 QdNA QJu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdYj QB6 QdYk QdYl QPX Qcny Qcnz QdYu QdYm.
Theorem YlGz input ctxt s0 k cut(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yjw1 start cut ->reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->cut+1<clock y ->
YbR start x ->YlJ x ->Yft x n ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
List.In(w2n b) [93] ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(exists m,Yft y m/\m+100<=n) \/QdYW.cold y.
Proof.
intros D start(Layout&U&P&Warm&Light&_)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct(YWw start x(proj1 M)At)as(head&Top&Past).
refine(YlGn input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In]in In;lia. }
destruct(classic(Yuc(dec_clock x)b \/YtV(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Case':Yuc en b \/YtV en b)by exact Short.
destruct(YgFv en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B&_&_).
split;[exact B|intros z rv Body;exfalso].
refine(YjuR en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In]in In|- *;tauto. }
destruct Light as(_&_&_&Tr&_).
refine(QdYu.range_transient_drop input ctxt s0 k(cut+1)D Tr head x y j pc b _).
cbn[List.In]in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End QdYv.

Module QdYw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC.


Import QbHl QAT Qap Qh3 QvN.


Import QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq.

Import QJs Qj8 QgA Qfb Qeo QZ QFs.

Import extra.
Import panProps.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap Qh3 Qoo QdH Qa8 QCY Qe8 Qg7 QdW QJ QdP QhT Qa2 Qaz Qby Qae.
Import Qbw Qds Qip Qao QN QfU QaU QDT QcK Qgn Qab QFs QdDr QU QcH QsK Qii QdU Qig Qaw Qam QQ QaF QSv.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qeo Qbg Qxf QMa QDf QbHY QbHj QbEh QbHZ QbEi QbHk QbHn QJs QbBf QY QT Qah Qa3 Qj8 Qfb FirstDirectRows Qb98 Qvz QZ Qap QFs Qh3 QaU Qoo QdH QQ Qa8 QCY Qe8 Qg7 QdW Qao QJ QdP QhT QN Qa2 Qaz Qby Qae.
Import list.
Import QbEe QrX Qa2 Qao QdW Qe8 QaU Qaz Qby Qa8 QiA QJ QT QQ QaI QaQ QN QaC QbHl QAT Qap Qh3 QvN QbHk QbHm QMa Qxf QDf QdP QhT QbBf Qbg QCY Qoo Qag Qbq QJs Qj8 QgA Qfb Qeo QZ QFs Qgn QbHo QbHn Qc2 QSv QPC Qqo QaE Qc7 Qat QbS QcV QXa QbU6 QSZ QXc.
Open Scope N_scope.
Import ListNotations.
Import QCa QxY QdUk QdLE Qqt.
Definition YlH0:=List.fold_left YkRa[strlit "is_warm_storage_key"] (Yuj|+ (strlit "sk_make",1700)).
Lemma YlH1 F:@Yds F(YaX YlH0).
Proof.
refine(YkRe F _ _(YmM _ _[(strlit "addr",One);(strlit "key",One)]_ One _ YOv _(QdUk.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table(f:funname):=if bool_decide(f=strlit "get_storage") ||bool_decide(f=strlit "warm_storage_key")then None else YaX YlH0 f.

 
Lemma early_table_sound F:@Yds F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct(_||_)%bool;[discriminate|exact(@YlH1 F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sload)with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sstore)with Some n=>n|None=>0 end.
Lemma load_early_checked:before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before Ysu 100 early_table Ykj7[] (Yh guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.

Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn(h t:state 64 F)ev rec kb kaddr n r k:
List.In fn[guestFn_op_sload;guestFn_op_sstore] ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(Yh fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->
Yh4 h ev rec ->spendable h ev<100 ->
before Ysu 100 early_table Ykj7[] (Yh fn)=Some n ->
evaluate(Yh fn,h)=(r,t) ->r<>Some TimeOut ->source_work YI(Yh fn)h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn YGH)by(unfold YGH;cbn[List.In]in*;tauto).
assert(Sites:forall o site f args,Ykj7 f=true ->YN site f args ->
Yhx(Yh fn)h(YXN h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold Ykj7 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(YjuF _ h ev rec M Fr Gap o site f args _ Here).
unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(YjuG _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(YwS fn h x z site args b ls rt q kb Handler(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YjuE h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
apply(YjuE h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(Ykj6 Ysu 100 early_table Ykj7(Yh fn)h ev(YXN h ev rec)M Fr _ _ _ _ _(early_table_sound F)Poor(Yh fn) []h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(YjuB h ev rec o x y Eq).
- intros o x W;exact(YjuC h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.QhT.YdiB(Yh fn)h(YXN h ev rec o)(YjuB h ev rec o)(proj1 M)Ykj7(Sites o)q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.

Print load_early.
Print store_early.
End QdYw.

Module QdYx.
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

Import Qe7 QnY Qk0 Qki Qjj QfA QkN QxX Qne QJj QA9 Qi4 Qga QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qc4 QaX Qbe Qb4 Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd Qcn Qa4 QQ Qeg QUO QPI QUZ QYZ QSS QY0 QTI QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QUg QlB QiR Qab QjZ Qai QaE Qcu Qr7 QJ QXY Qe4 QEz QN QjM Qi5 QG Qat Qba Qav Qff.

Import Qln QTD QUY QUH.

Import Qm8 Qjj QlU QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QUg QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qba Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qde Qcn Qcf QWV QWU Qr7 Qa4 QDf QZt QhT Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QYk QXc QCa QJu QB6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QCO QdYw.
Definition storage_cheap:=Eval vm_compute in N.max(YZY 84+(4+load_early)) (YZY 85+(4+store_early)).
Lemma load_route_steps:Ygc(n2w 84:word 64)dispatcher=Some(YZY 84,Some(Yld(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:Ygc(n2w 85:word 64)dispatcher=Some(YZY 85,Some(Yld(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:YZY 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:YZY 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k(x y:S)i j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV x ->
evaluate(YV,x)=(None,y) ->source_work YI YV x=Some i ->~YbS x y i ->
List.In(w2n b) [84;85] ->eval x(Yba(strlit "ev")0)=Some pc ->
let en:=Ybm(Ya5 x)pc in
eval en Yaq=Some(ValWord(w2w b)) ->source_work YI dispatcher(Ya0 en(w2w b))=Some j ->
YkjD x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J(ev&rec&Al&Fr&Gap&Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlR _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(YnJ x y i(proj1 Mx)Run W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaoQ x y i(proj1 Mx)Run W)as[Clean|(p&b' &z&j2&P1&F1&J2&Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as<-.
pose proof(Ykv x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YhzU input ctxt s0 k en D Site)as(bs&kb&Bs&Key&Fit&Fits).
change(w2n Qae.Yz)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,Ya0 en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv&E&_)|(exn&h&E&_)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r&Ran&Nt).
assert(One:forall v f body n,w2n b=v ->Ygc(n2w v:word 64)dispatcher=Some(YZY v,Some(Yld f)) ->
FLOOKUP Yi f=Some([],(Yh body,One)) ->List.In body[guestFn_op_sload;guestFn_op_sstore] ->
before Ysu 100 early_table Ykj7[] (Yh body)=Some n ->j<=YZY v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in*.
pose proof(YUK _ _ en u _ _ _(ex_intro _ _ Route)Fn(reached_root _ _)Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya0 en(n2w v))))in*.
assert(All:forall p u0,reached(Yh body)h p u0 ->FLOOKUP(globals u0)Qby.sk_key=Some(ValWord(YE bs))).
{ intros p u0 Here;pose proof(Yn _ _ _ _ _ _ Body Here)as Path.
destruct(Ylp input ctxt s0 k en p u0 D Site Path)as(b1&B1&Sk).
rewrite(YCv en u0 _(proj1 Me)Path),Bs in B1;injection B1 as<-;exact Sk. }
pose proof(Yk4 _ _ _ Route(Ya0 en(n2w v))eq_refl)as(_&Eq&Price).
rewrite Eq in Ran.
destruct(YaN YI(Yld f)(Ya0 en(n2w v)))as(l&L);rewrite L,J in Price.
assert(j=YZY v+l)by exact(Ykdn _ _ Price);subst j.
destruct(Ykdr f _ _ z r l(Me:mapped(Ya0 en(n2w v)))Fn Ran Nt L)as(r' &u' &h' &E' &Nt' &H' &Le).
pose proof(poor_handler body h u' ev rec kb(YE bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All
(Ywj x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In]in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _(One 84 _ _ _(eq_sym H)load_route_steps _(or_introl eq_refl)load_early_checked)load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _(One 85 _ _ _(eq_sym H)store_route_steps _(or_intror(or_introl eq_refl))store_early_checked)store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root(start:S):=forall s t credit j b i,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->Yft s credit ->
evaluate(YV,dec_clock s)=(None,t) ->YlM t ->source_work YI YV(dec_clock s)=Some j ->
List.In(w2n b) [84;85] ->~YbS(dec_clock s)t j ->YEe(dec_clock s)t b i ->j<=139+i ->
j<=139+storage_cheap \/exists m,Yft t m/\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwH(set_clock(k+3)s0)1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC(pc&Pc&Fetch&I)Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YV(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtH 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtE).
assert(Run':evaluate(YV,dec_clock x)=(None,y))by(rewrite Dx;apply YNz;[exact Run|discriminate]).
assert(On:Yao Yar x=true)by(apply YUL;[exists v;auto|lia]).
assert(On':Yao Yar y=true)by(apply YUL;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yca x)by(rewrite Up;exact(YjtL 3 _ _ _ _ At)).
destruct(YWw _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
destruct(YaN YI YV(dec_clock x))as(j2&W2).
assert(NC2:~YbS(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean). }
assert(Pc2:eval(dec_clock x)(Yba(strlit "ev")0)=Some pc)by(rewrite Dx,YLC;exact Pc).
assert(Fetch2:eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ rewrite Dx;change(Ybm(Ya5(more 3(dec_clock s)))pc)with(more 3(Ybm(Ya5(dec_clock s))pc));rewrite YLC;exact Fetch. }
destruct(YkjJ input ctxt s0(k+3)1 x y credit j2 pc b D(YjwI _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter
(YqT 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m&Pm&Deep)|Poor].
- right;exists m;split;[exact(YlO 3 t m Pm)|exact Deep].
- left.
assert(Poor':YkjD(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ywj x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End QdYx.

Module QdYy.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl QdYZ QdYh QdYi QdYm QdYo Q4s QdYp QdYr QdYv.
 
Definition YlH2 root(start:S)rate cheap:=forall s t k,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,w2n b<>71/\~YbS s t k/\YEe s t b j/\k<=139+j) \/YbS s t k).
Definition five_split root(start:S)rate cheap:=forall s t k,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~YbS s t k/\YEe s t b j/\k<=139+j) \/YbS s t k).

Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwH(set_clock(k+3)s0)1 ->Y0b QG.entry_call start ->
five_split QG.entry_call start rate cheap ->YlH2 QG.entry_call start rate(dear*5) ->139+QdYx.storage_cheap<=cheap ->139+YVN<=cheap ->
YQS QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=dear*32+rate*room s) ->
QdYp.ledger_rounds QG.entry_call start Y0E cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(QdYx.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YJr s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YV(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtH 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtE).
assert(Run':evaluate(YV,dec_clock x)=(None,y))by(rewrite Dx;apply YNz;[exact Run|discriminate]).
assert(On:Yao Yar x=true)by(apply YUL;[exact Act|lia]).
assert(On':Yao Yar y=true)by(apply YUL;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yca x)by(rewrite Up;exact(YjtL 3 _ _ _ _ At)).
destruct(YWw _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwI _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YS3 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YS3 y t i eq_refl eq_refl)).
destruct(YaN YI YV(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkE input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YD8 x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGB _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkF 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YHZ _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Yhd s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymq(set_clock(k+3)s0)x Yca(1+1)Mu(Qau.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLC;exact Pc|].
rewrite Dx;change(Ybm(Ya5(more 3(dec_clock s)))pc)with(more 3(Ybm(Ya5(dec_clock s))pc));rewrite YLC;exact Fetch. }
pose proof(YkkB input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Y0E t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm(Back _(YjE _ x y l Bank Stay Fx)))|lia].
- pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Y0E t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32/\exists n',Yft t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32/\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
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
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGx input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGz input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YlO 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGr input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(YlO 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlGm(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold YuY in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm3(Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(Ykkh input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YkjD(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ywj x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YklB input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(YlGW input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdYy.

Module QdYz.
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
Import Qeo Qo2 QUX QJs Qgl QyK QT Qa3 Qng QU Qb3 Qh2 Qan QZ Qap QbM Qx6 QCd Qbq QQ QCY Qbm QeF Qi7 Qab Qao QJ Qbw Qag Qaa QN QG Qd8 QD8 QDe Qad Qam QlH Qav Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.

 
 
Definition YlH3 {F}(P:state 64 F->Prop)(e:state 64 F)(ev rec hp0 st pad:word 64)x:=P x/\Yjm e x ev rec/\Yo x hp0/\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad).
Section Phrase.
Context {F:Type}(start e:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)(stmt:prog 64).
Hypothesis Cs:panSem.code start=Yi.
Hypothesis Root:reached QG.entry_call start stmt e.
Hypothesis M:mapped e.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Rlo:scratchStart<=w2n rec.
Hypothesis Same:forall x z,Yy z=Yy x ->P x ->P z.
Hypothesis HS:forall site f args,(Yzb f=true \/f=strlit "charge_gas") ->YN site f args ->YcE stmt e P site f args.
Hypothesis HE:forall u z amount rv,reached QG.entry_call start Yc9 u ->mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z.
Hypothesis HT:forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->P x ->P z.
Hypothesis Hf:w2n YG<=w2n hp0.
Hypothesis Hlim:w2n hp0<=w2n Yz.
Hypothesis As:aligned 3 st.
Hypothesis Ap:aligned 3 pad.
Hypothesis Sp:w2n st+200<=w2n pad.
Hypothesis Pf:w2n pad+136<=w2n YG.
Local Abbreviation Q:=(YlH3 P e ev rec hp0 st pad).
Lemma YlH4:forall x z,Yy z=Yy x ->Q x ->Q z.
Proof.
intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDl e x z ev rec D Bx)|]].
unfold Yo in*;rewrite G;exact(conj Hx(conj Sx Dx)).
Qed.
Lemma YlH5:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z.
Proof. intros x z D _ _;exact(YlH4 x z D). Qed.
Lemma YlH6:forall site f args,Y91 f=true ->YN site f args ->YcE stmt e Q site f args.
Proof.
pose proof YlH5 as T;pose proof YlH4 as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfQW x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 stmt e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfQW x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args(or_intror eq_refl)Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 stmt e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfQX x z args Yc9 ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Hit Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
Qed.
Lemma YlH7:forall site f args,effect_function Y91 5 f=true ->YN site f args ->YcE stmt e Q site f args.
Proof using All. exact(YoW _ _ Q YlH5 Y91 YlH6 M 5). Qed.
Lemma YlH8:forall q,YfQ7 q=true ->YdW stmt e Q q.
Proof.
pose proof YlH5 as T;pose proof YlH4 as T2.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfQ8 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjm e y' ev rec)by(apply(Y5g e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YQB stmt e Q(strlit "stack_push")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Yj7 stmt e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfQZ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybx(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YCU y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Yddl(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfQY(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YO3(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YQB stmt e Q(strlit "pc_add")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfQW y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args(or_introl eq_refl)Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Yj7 stmt e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YiL y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfQU x z r Q stmt e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
Theorem YlH9 p:Yj3 YfQ7(effect_function Y91 5)p=true ->YdW stmt e Q p.
Proof using All. exact(YAa stmt e Q YlH5 _ YlH7 M YfQ7 YlH8 p). Qed.
End Phrase.
End QdYz.

Module QdZ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnp QbRj QbRk QjL QMa QDf QbHU QbHT QbRu QY Qau Qfb Qan Qff QaJ QZ Qbe Qap QbM Qpz QoC QCd QUM Qbq QbB Qa4 QQ QaL Qbm QJ QN QG Qav Qae.
Open Scope N_scope.
Import Parameters.
Import Qeo Qo2 QUX QJs Qgl QT Qa3 Qng Qb3 Qh2 Qan QZ Qap QbM Qx6 Qbq QQ QCY Qbm Qab Qao QJ Qag QN QG Qd8 QD8 QDe Qad Qam QlH Qav Qae QjA QbRv QeF QU QyK Qbw QCd Qi7 Qaa.

Import Qgn Qjo Qa4 Qbe QaJ Qac QbT.
Import IRLowerReadDebit(charge_call_exact,charge_never_returns).
Import QdYz.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition kstate {F}(e:state 64 F)ev rec hp0:=YlH3(fun x=>YhB e x ev rec)e ev rec hp0 Yc8 Yc7.
Definition kallow:=effect_function Y91 5.
Lemma YlHA {F}(start e:state 64 F)stmt ev rec hp0:
mapped start ->reached QG.entry_call start stmt e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->Y24 e ->
(forall site f args,kallow f=true ->YN site f args ->YcE stmt e(kstate e ev rec hp0)site f args) /\
(forall p,Yj3 YfQ7 kallow p=true ->YdW stmt e(kstate e ev rec hp0)p).
Proof.
intros M Root Me Fr Gap Rlo Hf Hlim((_&_&As&Ap&Sp&Pf) &_).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
assert(HT:forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->YhB e x ev rec ->YhB e z ev rec).
{ intros x z Limit G Keep Sx Sz((_&L) &B).
change(w2n Yz)with scratchStart in Limit.
assert(Cells:forall i,i<=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(conj Sz(YrQ x z ev L(Cells 32 ltac:(lia))))|].
rewrite(YML x z ev(Cells 64 ltac:(lia))(Cells 192 ltac:(lia)));exact B. }
split.
- exact(YlH7 start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo
(fun x z E=>YmL e x z ev rec E) (Yfgz _ e ev rec Me Fr Gap) (YZu start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
- exact(YlH9 start e ev rec hp0 _ _ _ stmt(proj1 M)Root Me Fr Gap Rlo
(fun x z E=>YmL e x z ev rec E) (Yfgz _ e ev rec Me Fr Gap) (YZu start e ev rec M Fr Gap)HT Hf Hlim As Ap Sp Pf).
Qed.
Lemma YlHB {F}(e x:state 64 F)ev rec hp0:kstate e ev rec hp0 x ->kstate x ev rec hp0 x.
Proof.
intros((A&_) & (_&Bf) &K).
exact(conj(conj A(N.le_refl _))(conj(conj(conj(proj1 A)(fun _ _=>eq_refl))Bf)K)).
Qed.
 
Lemma YlHC {F} stmt(e s t:state 64 F)ev rec hp0 key sh f es q v:
mapped e ->(forall site f args,kallow f=true ->YN site f args ->YcE stmt e(kstate e ev rec hp0)site f args) ->
kallow f=true ->reached stmt e(panLang.DecCall key sh f es q)s ->kstate e ev rec hp0 s ->
evaluate(panLang.DecCall key sh f es q,s)=(Some(panSem.Return v),t) ->
exists u last w,reached stmt e q u/\mapped u/\kstate e ev rec hp0 u/\locals u=locals s|+ (key,w) /\
evaluate(q,u)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
(forall env i,QSv.fits env s ->QSv.Y78 f(List.map(QSv.erange 6 env)es)=Some i ->exists n,w=ValWord n/\QSv.Yjty n i).
Proof.
intros Me Calls Al Site K E.
pose proof(path_mapped _ _ _ _ Me Site)as Ms.
destruct(Yh0 stmt e s t key sh f es q _ Site E Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof(Calls(panLang.DecCall key sh f es q)f es Al(conj eq_refl eq_refl)s bd ls rt r0 z Site K Entry Body Fl0)as Kz.
destruct Cases as[(val& -> &Next&last&Tail&Ft)|(tag&ex& -> &Bad&_)];[|discriminate Bad].
exists(set_var key val(set_locals(locals s)z)),last,val.
split;[exact Next|split;[exact(path_mapped _ _ _ _ Me Next)|split;[exact Kz|split;[reflexivity|split;[exact Tail|split;[exact Ft|]]]]]].
intros env i Fit R;destruct Entry as(vs&A&L&_);exact(QPC.Yju8 s z f es vs bd ls rt val env i Ms Fit A L Body R).
Qed.
Definition YlHD:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition YlHE:prog 64:=match Yrh with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))=>q|p=>p end.
Definition word_cost:list(exp 64):=[panLang.Op asm.Add[panLang.Const(n2w 30);Panop Mul[panLang.Const(n2w 6);panLang.Var Local(strlit "w")]];panLang.RField 0(panLang.Var Local(strlit "x"))].
Lemma YlHF:Yrh=
DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]
(DecCall(strlit "size")(Comb[One;One;One;One])(strlit "stack_pop")[]
(DecCall(strlit "n")One(strlit "sat_word")[panLang.Var Local(strlit "size")]
(DecCall(strlit "w")One(strlit "words_of")[panLang.Var Local(strlit "n")]
(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[panLang.Var Local(strlit "start");panLang.Var Local(strlit "size")]
(DecCall(strlit "cost")One(strlit "add_sat")word_cost(Seq YlHD YlHE)))))).
Proof. vm_compute;reflexivity. Qed.
Lemma YlHG:Yj3 YfQ7 kallow YlHE=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
Lemma YlHH:Yj3 YfQ7 kallow YlHD=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjvN:QSv.Y78(strlit "add_sat")(List.map(QSv.erange 6[(strlit "w",(0,576460752303423487))])word_cost)=Some(30,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma YlHI:kallow(strlit "stack_pop")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHJ:kallow(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHK:kallow(strlit "words_of")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHL:kallow(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHM:kallow(strlit "add_sat")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHN:QSv.Y78(strlit "words_of")(List.map(QSv.erange 6[])[panLang.Var Local(strlit "n"):exp 64])=Some(0,576460752303423487).
Proof. vm_compute;reflexivity. Qed.
Local Opaque kallow YlHE Yrh.
Theorem YlHO {F}(start e y:state 64 F)ev rec v:
mapped start ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->Y24 e ->
Yh4 e ev rec ->evaluate(Yrh,e)=(Some(panSem.Return v),y) ->spendable y ev+30<=spendable e ev.
Proof.
intros M Root Me Fr Gap Rlo Buf Arena Ready Live Run.
pose proof Ready as((Ste&Pde&_) &Fl).
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
destruct(YlHA start e Yrh ev rec hp0 M Root Me Fr Gap Rlo Hf Hlim Ready)as(Calls&Phrases).
assert(K0:kstate e ev rec hp0 e).
{ exact(conj(conj Live(N.le_refl _))(conj(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))(conj Ptr(conj Ste Pde)))). }
lazymatch type of YlHF with _= ?b=>assert(S0:reached Yrh e b e)by(rewrite<-YlHF;exact(reached_root Yrh e))end.
rewrite YlHF in Run.
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHI S0 K0 Run)as(u1&l1&w1&S1&M1&K1&L1&R1&F1&_).
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHI S1 K1 R1)as(u2&l2&w2&S2&M2&K2&L2&R2&F2&_).
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHJ S2 K2 R2)as(u3&l3&w3&S3&M3&K3&L3&R3&F3&_).
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHK S3 K3 R3)as(u4&l4&w4&S4&M4&K4&L4&R4&F4&W4).
destruct(W4[] (0,576460752303423487)ltac:(intros x i Q;discriminate Q)YlHN)as(words& -> &Wr).
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHL S4 K4 R4)as(u5&l5&w5&S5&M5&K5&L5&R5&F5&_).
assert(Fw:QSv.fits[(strlit "w",(0,576460752303423487))]u5).
{ intros x i Q;unfold QSv.look in Q;cbn in Q.
destruct(bool_decide(strlit "w"=x))eqn:Ex in Q;[|discriminate Q].
apply bool_decide_spec in Ex;subst x;injection Q as<-.
exists words;split;[|exact Wr];unfold Ya;rewrite L5,FLOOKUP_UPDATE;cbn;rewrite L4,FLOOKUP_UPDATE;cbn;reflexivity. }
destruct(YlHC _ e _ _ ev rec hp0 _ _ _ _ _ v Me Calls YlHM S5 K5 R5)as(u6&l6&w6&S6&M6&K6&L6&R6&F6&W6).
destruct(W6 _ _ Fw YjvN)as(cost& -> & (Lc&_));cbn[fst]in Lc.
destruct(YkM _ e u6 l6 _ _ _ S6 R6)as[(o&E&Bad)|(u7&E&S7&R7)].
{ injection Bad as<-;exfalso;exact(charge_never_returns _ _ _ _ E). }
assert(Site:reached Yrh e YlHD u6)by(eapply reached_child;[exact S6|apply seq_left_run]).
pose proof(Phrases _ YlHH u6 None u7 Site K6 E Logic.I)as K7.
pose proof(path_mapped _ _ _ _ Me S7)as M7.
assert(Vc:eval u6(panLang.Var Local(strlit "cost"))=Some(ValWord cost)).
{ cbn[eval];rewrite L6,FLOOKUP_UPDATE;cbn;reflexivity. }
pose proof(charge_call_exact _ cost u6 u7 ev M6 Fr(proj1(proj1(proj1(proj1(proj1 K6)))))Vc E)as Exact.
pose proof(YlHB e u7 ev rec hp0 K7)as K8.
assert(Ready7:Y24 u7).
{ destruct Ready as((_&_&Rest) &_);destruct K7 as(_&_&Hp&St&Pd);split;[exact(conj St(conj Pd Rest))|].
intros hp Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exact Hf. }
destruct(YlHA start u7 YlHE ev rec hp0 M(Yn _ _ _ _ _ _ Root S7)M7 Fr Gap Rlo Hf Hlim Ready7)as(_&Paid).
pose proof(Paid _ YlHG u7 _ l6(reached_root _ _)K8 R7 Logic.I)as K9.
pose proof(proj2(proj1 K9))as Tail.
pose proof(proj2(proj1 K6))as Before.
assert(Eq:Yl y=Yl l6)by congruence.
change(spendable(Yl y)ev+30<=spendable e ev);rewrite Eq;change(spendable l6 ev+30<=spendable e ev);lia.
Qed.
End QdZ0.

Module QdZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnY QkN QxX Q2p Qnp Qdg QbPQ QyA Qj8 Qb3 QEm QaJ Qep Qc4 QaX Qbe QbF Qap Qb4 Qak QbI Qa4 QQ QN3 QE0 QbP Qbm QaE QCi QCZ QJ Qju Q4W QUl QN QG Qat Qba Qgn Qlx Qav.
Import SourceSemantics.
Import QiN QCm QCp QBR Qcn Qde Q3r Qx9 QOR QTI QdDq QfY QWY QbSO Qcu Qi5 QbRl QbRs Qnp QbRj QjL Qga QDf QbRt QbHT QbRr Qdg Qff Qi7 QiR QnH QUl QbU Qa3 Qbm QdQ Qi3 QaO Qjq QaL Qac QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz Qam Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV.

Import QJa QJe QII QK3 QqB Qdy QKy QlJ.

Import Qwk QadF Qxa Q7F QdJ Qjp Qrs QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QbCR QeF Qe2 QbCV.

Import QGQ Qnr Qzm Qrb QwR QwY QbI Qd3 Qce QnO QBk QbZ QHS Qc4 QNm QA5 Qkn QbP Qgy QJp QLg QkA Qfb Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 QCs Qym QqE QJg Qtn Q6j QIi Qiu QwH QbCW Qu5 QDS Qbw QKI QbCO.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import QjC QjJ Qis QqN QYa Q8X Q9P Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA QbBT.

Import QbBe Qe3 QdQ Qr6 QaF Qb7 QaL Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe.

Import Qnr QaJ QeF Qap Qps QaX Qjo QaD QIC Qbm Qeo QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg Qk3 Qck QcP QbB Qr7 Qdn QQe Qcx QdO QpG Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qce Qqc QBF QjB Qbi Qbh QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Q4m QyK QbBs Qd8 QbC6 QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 QbF Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH Qx6 QUX QDe QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import Ast HostMemory.
Import Qbr6 QbrU QbXI QgA QjT Qgn QjA QbYM QbXX QbXa QbYJ Qbum Qbuo Qbup QbrV QDo Qbuu Qbus QbYx QbXL QbYI QbkM Qbux Qbuy QbXZ Qto QbhQ QbhS Qef QCe QHg QbhV Qiz Qcv QY QT Qa3 Qke Qan QaJ QZ QfN QaF QbM Qcs QaU QqH QaN QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qbz Qkm Qaa QN Qaq QdF Qa2 QcL4 QwN QbEK Qkb Qj8 Qaj QG.
Import panSem.
Import Qxq Qit Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import alignment.
Import SourceSemantics.
Import QjA Qap Qkb QdX QbT Qkz Q1p QGL QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.

Import Qn2.
Import QnY BBPc Q6Y QpS QnH QQT Q1q QpI QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QCm QCp QBR QjZ QaG Qep Q2p QbSO Qx9 QiR QbC3 Qi7 QbRu Q60 QPI QPC QPX QdDs Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c Qw1 QkR.
Import Q52 Qsg QPI Qep QCm QCp QBR.

Import Qbg QbHU QbU6 QbU8 QbYu QbrL QbrN Qc65 QbrM QbHk Qiz QWS QNW Qd3 Qvz QbU QbNG Qh3 QpP QbNF QcJu QdW QhT Qba QcJs QbNn QbNo Qxf QU Qet QZ Qbq Q50 QbDA QbCw QbRy Qbw QaS Qd8 QcA Qbz QDx QbS2 Qkv Qa9 QEe QcJt Qag Q1p Qsu QWR QGL QgZ QeE Qau QaT QcY Qdx Qmz Qca Qbk QbBm Qc8 QbBl QCN QbMN QbMM QbHw Qfb QbHv QbHa QbHu QbHo QbHj Qah QT7 QRu QayS QayR QayU QwN Qawt QdH Qaf Qc1 Q8O QaV QJ8 Qjg QZ5 QbMQ QbHi Qcd Qac Qa2 Qao QcM Qaq QwH Qi4 QMa QWY QbSL Qar QKI QT Qke Qgw Qan Qff Qn5 QbSM QgL QaU QtZ QqH QbT QbP Qbm QDS Qiu Qaa QkE Qgn Qu5 Qae.
Import QbHn QGW QAT QGa FirstDirectRows QDf QaI Qby Qaz QaC Qa8.
Import Qid QbRQ Qjj BBCopy Qdg Qt4 Qvr QcKG Qj8 Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QcO QSX QcNf QjT QcKy QcNV QcKF QcJv QcJp QbB Qa4 QQ QaL Qjo Qab Qai QaE QJ Qe4 QN Q7Y QAu QG Qat Qru QpI Qil Qav.
Import Qe7 QcPd QUG QcPP QcPe QY Qkb.
Import HostMemory.
Import Qe7 QLn QkP Qi4 QfY Qdg Qt4 Qvr Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 Qjo QaE Qcu QAt Qkt QPH QAu Qat Qru QuP Qil Qjk Qrt Qe4 Qiv Qb3 QmG QaB QDr QcA QaF Qbn Qbz Qbo QzR Qmc Qas Qc0 QhR Qad Qcp Qjl Q1K Qxf QIQ Qe2 Qke Qnk QcH Qaj Qn5 QgL Qbq QqH QeF QeI Qgr QkE Qae QXV Q6W Qr2 QwP Qaz Qa8 QwH QVN QMa QWY QCN Qgw Qj8 Qan Qff QaJ QtZ QbT QbP Qbm Qai Qaa QG Qgn Qu5 QVE QwN.
Import Q3H BBCopy QbM Qd8 QaL.
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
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

Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG QIQ QVN QWf QMM QOl Q3y QSX QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj Qn2 Qtt QjL Qnp QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaL QJ Qbe QaX.
Import SourceSemantics.
Import Qbm.

Import Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qff Qju Qne QcL Qcd.
Import QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai QoI Qdg BBCopy.
Import QjL Qn2 Qnp Qga Qhl.
Import SourceSemantics.
Import Qjk QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import QbrK QbSP Qca8 QXy Qw1 QkR Q52 Qcnx Qsg QPC QSv QXa QdDv QPI QSS QPX QWC QEm Q4W QbI QbY Qh7 Qqi Qju Qjv Qi8 QTw Q2p QWt QbS Qat QaE Qqo QSZ QXc QCa QdN9 QdNA QJu.
Open Scope N_scope.
Import ListNotations.
Import QdYr QdYq Qpz QoC QCd QUM QbRv QdZ0.
Local Opaque evaluate Yi guestAst dispatcher Yrh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YlHP input ctxt s0 k(x y:S)pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 x ->w2n b=32 ->eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
YlGv start x y pc b.
Proof.
intros D start Ax Byte Fetch;unfold YlGv;set(en:=Ybm(Ya5(dec_clock x))pc)in*;intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
assert(Op:w2w b=(n2w 32:word 64))by(unfold w2w;rewrite Byte;reflexivity).
rewrite Op in Fetch|- *.
assert(Ae:Y8 en)by exact Ax.
pose proof(YcD en ev rec(proj1 Al))as Low.
pose proof(YRP start en M(Qau.Yae guestAst _ s0 D)Site)as Ready.
split;[exact(YfYB input ctxt s0 k en u ev rec D Site Fetch Me Fr Gap Low(proj1 Al)Buf Ae Ready Call)|].
pose proof(Yfgv start en u _ _ _ YfY7 YfY6 Site Fetch Me Call)as Hit.
intros z rv Disp;refine(YlGt en z _ _ _ rv ev YfY7 YfY6 Me _ Disp).
intros v t Body.
pose proof(YlHO start _ t ev rec v M Hit Me Fr Gap Low Buf Ae Ready Al Body)as Drop.
change(spendable t ev+30<=spendable en ev)in Drop;lia.
Qed.
Theorem YlHQ input ctxt s0 k(x y:S)n j pc(b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 x ->reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->
YbR start x ->YlJ x ->Yft x n ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
w2n b=32 ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(exists m,Yft y m/\m+5<=n) \/QdYW.cold y.
Proof.
intros D start Ax Loop On Run Bank Meter Pot W NC Byte Pc Fetch.
exact(YlGw input ctxt s0 k b x y n j pc D ltac:(rewrite Byte;discriminate)Pc Fetch Bank Meter Loop On Run Pot W NC
(YlHP input ctxt s0 k x y pc b D Ax Byte Fetch)).
Qed.
End QdZ1.

Module QdZ2.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl QdYZ QdYh QdYi QdYm QdYo Q4s QdYp QdYr QdYv.
 
Import QdYy.

Definition money {F} dear deposit last(s:state 64 F)q:=exists n l b,Yft s n/\frames s l/\(b=last \/b=0/\cold s) /\q=dear*n+deposit*N.of_nat l+b.
Lemma money_data {F} dear deposit last(s t:state 64 F)q:memory t=memory s ->globals t=globals s ->money dear deposit last s q ->money dear deposit last t q.
Proof.
intros Me G(n&l&b&Pn&Fs&B& ->);exists n,l,b.
split;[exact(YQQ s t n G Me Pn)|split;[exact(YS3 s t l Me G Fs)|split;[|reflexivity]]].
destruct B as[B|(B&C)];[left;exact B|right;split;[exact B|]].
intros ev rec A R;unfold YF in A;rewrite G in A,R;pose proof(C ev rec A R)as V;unfold Yhd,Qba.Ybi,Yj in*;rewrite Me;exact V.
Qed.

 
Definition hash_split root(start:S)rate cheap:=forall s t k,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->room t<=room s/\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In(w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93;32] /\~YbS s t k/\YEe s t b j/\k<=139+j) \/YbS s t k).
 
Definition whole_bytes:=[84;85;240;245].
Definition whole_split root(start:S)rate high:=forall s t k b j,reached root start YV s ->mapped s ->has_heap s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->~YbS s t k ->List.In(w2n b)whole_bytes ->YEe s t b j ->k+rate*room t<=high+rate*room s.
Theorem priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwH(set_clock(k+3)s0)1 ->Y0b QG.entry_call start ->
cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
hash_split QG.entry_call start rate cheap ->five_split QG.entry_call start rate five ->YlH2 QG.entry_call start rate five ->139+QdYx.storage_cheap<=cheap ->139+YVN<=cheap ->
YQS QG.entry_call start rate middle ->
(forall s t j,reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=clean+rate*room s) ->
whole_split QG.entry_call start rate high ->
QdYf.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lm3 Lm4 Lm5 Lm6 Lm7 Lm8 Split Hash Five Cs Cc Medium CleanPrice Done s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(QdYx.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YJr s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,Yft t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,Yft t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Stops:forall Q,frames t l ->bal=last ->cold t ->Q<=last ->j+rate*room t<=Q+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Q Fq Eb Cold B W';exists(dear*m+deposit*N.of_nat l+0),Q;pose proof(Loss m 0 ltac:(lia)).
split;[exists m,l,0;auto 7|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YV(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtH 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtE).
assert(Run':evaluate(YV,dec_clock x)=(None,y))by(rewrite Dx;apply YNz;[exact Run|discriminate]).
assert(On:Yao Yar x=true)by(apply YUL;[exact Act|lia]).
assert(On':Yao Yar y=true)by(apply YUL;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yca x)by(rewrite Up;exact(YjtL 3 _ _ _ _ At)).
destruct(YWw _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwI _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YS3 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YS3 y t i eq_refl eq_refl)).
destruct(YaN YI YV(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkE input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YD8 x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkF 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YHZ _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Yhd s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymq(set_clock(k+3)s0)x Yca(1+1)Mu(Qau.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLC;exact Pc|].
rewrite Dx;change(Ybm(Ya5(more 3(dec_clock s)))pc)with(more 3(Ybm(Ya5(dec_clock s))pc));rewrite YLC;exact Fetch. }
pose proof(YkkB input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->
exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YD8 x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YlO 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)whole_bytes ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter M Heap Run W NC Wb Op). }
assert(Which:w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=middle+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]].
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Hash _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(QdZ1.YlHQ input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold YuY in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGx input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGz input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGr input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlGm(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold YuY in Mem;cbn[List.In]in Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In]in In2|-*;tauto).
destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+refine(Stays m3 98 high Pm3(Back _(YjE _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(Ykkh input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 98 high(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _(Whole Wb));lia.
+pose proof(YD8 x _ _ Fx Fa)as<-.
refine(Opens m3 196 high(YlO 3 t m3 Pm3) (Back _ Fb)Funded _ _(Whole Wb));lia.
+apply Cheap.
assert(Poor':YkjD(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ywj x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YklB input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(YlGW input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(YD8 x _ _ Fx Fa)as<-.
refine(Opens m3 98 middle(YlO 3 t m3 Pm3) (Back _ Fb)Funded _ _ Mid);lia.
+refine(Stops middle(Back _(YjE _ x y l Bank Stay Fx))Funded Off Lm3 Mid).
Qed.
End QdZ2.

Module QdZ3.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd Qah Qb5u QmT QbF QaF QQ QaL QaE Qcu Qac Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qat Qad Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9.

Import Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(YfU,Ya5(dec_clock x))=(None,a) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
evaluate(YfL,ep)=(None,b) ->
eval(YcQ(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeG(strlit "go") (YfU,Ya5(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeG(strlit "go") (Qd1.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeG(strlit "go") (YfL,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLP;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Ygt(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Import QiN Qba QdYa.
End QdZ3.

Module QdZ4.
Import QkG QZ Qae QcO.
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

Import Qjj Qo3 Q9g Qd4w QWh Qkx Qd4y QPW Qyt Qd50 Qd4z Qd51 QxV Qai QdK Qik QJ QHL Qln QcUg QwU Qny QdD QN QG Qfs QpH QlU.
Open Scope N_scope.
Import ListNotations.
Import QvD Qcf Qxc.
Local Opaque evaluate Yi guestAst.
Import QkG QaF QlQ QlB Qd3e QaL QbB Qbe Qa4 QcO.

Import QdDz Qd3l Qpj Qw6 QkB Qwb QoR Qac QQ Qaj Qab QaX Qcm Qaa QaM QbI.

Import Parameters.
Import QZ QdE4 QdYc Qap QY QiN Qba.

Import Qau Qde Qcn Qai QeM QeO Qfm QiJ QdYd QdYa Qo6 QdNF QdCO QdAP Qfb QdZ3 Qd3l QbP QbY Qcy QU Qat QaE QdYe.
End QdZ4.

Module QdZ5.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Q3e Qba.
 
Import QdYf.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (terminal rate:N).
Hypothesis Steps:Y0b root start.
Hypothesis Rounds:QdYf.paid_rounds root start P rate.
Hypothesis Dear:Yb7 rate root start YV terminal.
 
Variable rebate:state 64 F->N.
Hypothesis Final:forall s u n p,
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
Yft s n ->P s p ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->~YlM u ->
rebate u<=4*(n-1)+p.
Theorem refund_loop:forall n p s r t k,Yft s n ->P s p ->has_heap s ->reached root start Yca s ->mapped s ->YlM s ->
evaluate(Yca,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yca s=Some k ->
k+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Final rebate.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M On E NT W.
pose proof(YaxU s n Pot)as Positive.
assert(Idle:forall x h,~YlM x ->has_heap x ->evaluate(Yca,x)=(r,t) ->source_work YI Yca x=Some h ->
h+owed rate r t<=4+rate*room x/\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YkjN x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
pose proof On as(v&G&NZ).
unfold Yca in E,W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YV,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI YV(dec_clock s))as[j J].
assert(Inside:reached root start YV(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-Ybb,J in W;change(YI(While Yar YV))with 4 in W.
assert(Least:4<=4*n)by lia.
assert(Stop:4+(j+0)+owed rate res u<=4+4*n+terminal+p+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Yca u=Some h ->evaluate(Yca,u)=(r,t) ->
4+(j+h)+(owed rate r t+(match r with None=>rebate t|_=>0 end))<=4+4*n+terminal+p+rate*room s/\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as ->by(destruct Way as[->| ->];[reflexivity|exfalso;exact(Y9p _ _ _ B)]).
assert(Next:reached root start Yca u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YQ _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(YlM u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m&Pm&Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' &g&Pp&Cost&Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Active Rest NT H)as(Sum&Ha);split;[|exact Ha].
lia.
- destruct(Idle u h Off Hu Rest H)as(A&Ha);split;[|exact Ha].
pose proof(Final s u n p Site M On C Pot Second Heap B Off)as Cap.

destruct(idle_loop_end u r t Off Rest)as[(-> & ->)| ->];lia. }
destruct(YaN YI Yca u)as[h H].
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[apply YkjK in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Y9p _ _ _ B)];
change(While Yar YV)with Yca in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YkjK in W;subst k;apply Go;auto.
Qed.
End Ledger.
End QdZ5.

Module QdZ6.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e QdYV QdYZ QdYa QbB QeM QcO QdYf QdZ5 QdZ2 QeO QG.
Section Spend.
Context {F:Type} (root:prog 64)(start head:state 64 F)(dear deposit last terminal rate:N).
Local Definition tracked(x:state 64 F)p:=money dear deposit last x p/\ QbB.driver_prefix head x.
Hypothesis Steps:Y0b root start.
Hypothesis Rounds:QdYf.paid_rounds root start(money dear deposit last)rate.
Hypothesis Dear:Yb7 rate root start YV terminal.
Lemma YlHR:QdYf.paid_rounds root start tracked rate.
Proof using Rounds.
intros x u n p k R M A C G(B&Pre)H E On Work.
destruct(Rounds x u n p k R M A C G B H E On Work)as(q&g&Q&Pay).
exists q,g;split;[split;[exact Q|]|exact Pay]. eapply prefix_next;[exact Pre| |exact E].
destruct A as(w&Eval&NZ). unfold Yao;rewrite Eval;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
now rewrite(proj2(N.eqb_neq _ _)C).
Qed.
Variable left:state 64 F->N.
Hypothesis Close:forall s u ev,QbB.driver_prefix head s ->
reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_heap s ->
evaluate(YV,dec_clock s)=(None,u) ->~YlM u ->
left u<=liquid s ev.
Theorem YlHS s t k n p gas:QbB.driver_prefix head s ->
Yft s n ->money dear deposit last s p ->n<=gas+2 ->p<=dear*(gas+2)+deposit+last ->
has_heap s ->reached root start Yca s ->mapped s ->YlM s ->
evaluate(Yca,s)=(None,t) ->source_work YI Yca s=Some k ->
k+rate*room t<=4+8+terminal+2*dear+deposit+last+(4+dear)*(gas-left t)+rate*room s/\has_heap t.
Proof using Steps Rounds Dear Close left.
intros Prefix Pot Q A B Heap Site M On E W.
assert(Final:forall x y m q,reached root start Yca x ->mapped x ->YlM x ->clock x<>0 ->
Yft x m ->tracked x q ->has_heap x ->evaluate(YV,dec_clock x)=(None,y) ->~YlM y ->
(4+dear)*left y<=4*(m-1)+q).
{ intros x y m q R Map Run Time G(Bank&Past)Mem Step Stop.
pose proof G as(ev&rec&chain&Global&_).
pose proof(Close x y ev Past R Map Run Time Global Mem Step Stop)as Rem.
destruct Bank as(m1&l&v&Pm&_&_& ->).
pose proof(YJr _ _ _ G Pm)as<-.
assert(S:liquid x ev+1<=m).
{ destruct G as(e0&rec0&c0&E0&R0&Ch& ->).
rewrite Global in E0;injection E0 as<-.
inversion Ch;subst;unfold liquid,Ygz;cbn[List.fold_right];unfold YGA;cbn[fst snd];lia. }
nia. }
destruct(QdZ5.refund_loop root start tracked terminal rate Steps YlHR Dear
(fun y=>(4+dear)*left y)Final n p s None t k Pot(conj Q Prefix)Heap Site M On E ltac:(discriminate)W)as(S&H).
change(owed rate None t)with(rate*room t)in S;cbn beta iota in S;split;[|exact(H eq_refl)].
pose proof(N.mul_le_mono_l _ _ dear A);nia.
Qed.
End Spend.
End QdZ6.

Module QdZ7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e QdYV QdYZ QdYa QbB QdYe QeM QcO QdYf QdZ2 QdZ4 QeO QG.

Import QdZ6 Quy QaZ QeX Qcm Qaa QTw.
End QdZ7.

Module QdZ8.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT Qav Q09 Qsj QsL Qob QzQ.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl.
Import words.
Import Qta Qwr QY QbW Qat QbS QJ Qa4 QfU Qye QiN Qfa QCC QQa QbY Q6r Qcy QTw Qc9 QtP Qyo QpD QjQ Qba QHe Qbe QaL QaE Qc7 Qqo QQ QaX QYk QdNC Qgk Qfp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Import Q3e QdYV QdYZ QdYa QbB QdYe QeM QcO QdYf QdZ2 QdZ4 QeO QG.

Import QdZ6 Quy QaZ QeX Qcm Qaa QTw QdZ7 QqR Qgn QXk.
 
End QdZ8.

Module QdZ9.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdYS QJb Qbk Qax QVA QbE.
End QdZ9.

Module QdZA.
Import QcUe.
Import Base.
Import extra.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 QkA Qce Qjt QZ QlN QjU QaF QbM Qaj QmU QqQ Qiy QoB Qq5 QbI QaU QQ QbT QaL Qns Qdk Qk1 Qab Qai QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Qik Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa QN QG Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH.
Import HostMemory.
Import Qe7 Qk0 Qjj BBCopy QtI QqV Qqk Qdg Qau Qb3 Qaj Qs2 QQ Qai QtJ Qe4 Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR.
Import Parameters SourceSemantics.
Import Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt QbM Qcz QcO QlT Qo3 Qid Qlc QdH Qb3 QkM Qd3 QaJ QZ Qac Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QRO Qqv QaF Qag Qap QbM6 QbIM QbIJ QbPd QbI2 QbI3 QbI8 Qaa QJ Qao Qaf QG QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0 QaF6 Qav QxK Q7f QbX QZb QbNq Qda QbZ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT QXB Q97 QXp QNJ QNs QcR QcUX QWM QjH QcUW QCk Qtm Qu9 Q0D Qbu Qce Qah QDT.
Import panSem.
Import Qa9f Qbn Qce QJ Qac Qaa Qaf QN QT Qbw QQ Qao QI3 Qam Qtm Qu9 Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import Qf8 Q0D QUx Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QNs QNJ Qtm QWM QCk QcUX.
Import ffi.
Import lemmas.
Import QBu QbU Qwr Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau QfW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Import SourceSemantics.
Import QcUP QcUT QcUU QcUS QcUV Qa9f Qoz QaA9 Qqv QJJ Qf8 QaF QQ QG Qac Qaj Qau QbZ Qao Qcn Qde QcUc QcUQ QdK Qik QvT Qjs Qai Qav QcUd QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY QYA.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdZ9.
Definition YlHT(sys post:S)ev rec gas:=
exists u work,reached Yal sys(Seq preparation prepared)u/\evaluate(preparation,u)=(None,post) /\
source_work YI preparation u=Some work/\YiSP u ev rec gas.
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yal sys ->
(forall proc msg,lower<=clock proc ->reached Yal sys Ych proc ->Ya proc(strlit "msg")msg ->YbQT proc msg/\Ybi proc msg 40<=budget) ->
lower<=clock s ->reached Yal sys prepared s ->exists ev rec gas,Yjf ev rec[] /\gas<=budget/\YlHT sys s ev rec gas.
Proof.
intros D start Top Fund Time Site0;pose proof(YNZ start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(Ykzo start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YNZ start sys Top _ _ At0)as At;pose proof(YNZ start sys Top _ _ Enter0)as Enter.
destruct(Ykzp start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbQU proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybi en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybi,Yj;rewrite Memory;exact Amount. }
pose proof(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeE input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSO en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSP v child rec gas).
{ intros v Eq;apply(YiSQ v child rec gas(YyR z v _ _ _ Eq Credit)).
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaN YI preparation u)as(work&W).
exists child,rec,gas;split;[exact Geo|split;[exact Bound|]].
exists u,work;exact(conj At0(conj Prep(conj W(Copy u Back)))). }
Qed.
Theorem YlHU input ctxt s0 k lower(sys post:S)cap child rec gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower+1<=clock post ->cap<=200000000 ->YjWg start lower cap ->reached QG.entry_call start Yal sys ->
Yjf child rec[] ->gas<=cap ->YlHT sys post child rec gas ->
QqR.root_credit post child rec gas/\
exists u,reached Yal sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord child).
Proof.
intros D start U P Cut Cap Cases Top Geo Gas(u&work&To&Prep&Work&Meter).
pose proof(YNZ start sys Top _ _ To)as Ready.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
split;[|exists u;split;[exact(reached_child _ _ _ _ _ _ To(seq_left_run _ _ _))|exact Ev]].
assert(Fund:QqR.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YBd u post work(YP _ _(proj1 M)_ _ At)Prep Work)
as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(YyR u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcCp QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd9E input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd9C input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yj en child 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Ywc _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YyR fin post _ _ _ End
(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(Yn _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext
(YyR u en _ _ _ Same Fund)Done)).
Qed.

Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YYW start lower ->
Yiu start lower ->
reached QG.entry_call start Yal sys ->
budget<=16777216 ->
(forall proc msg,lower<=clock proc ->reached Yal sys Ych proc ->Ya proc(strlit "msg")msg ->Ybi proc msg 40<=budget) ->
forall h,lower<=clock h+1 ->reached Yal sys driver h ->
exists ev rec gas,gas<=budget/\ QqR.root_credit h ev rec gas/\
exists u,reached Yal sys preparation u/\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev).
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YLH start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWi input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjWf input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Ykzc sys h(Ykze start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YNZ start sys Top _ _ At0)as At.
destruct(Ykzd sys x(Ykze start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:exists ev rec gas,Yjf ev rec[] /\gas<=budget/\YlHT sys post ev rec gas).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj13 start proc msg lower M Sources Warm Deploy Child Cut(YNZ start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct Meter as(ev&rec&gas&Geo&Cap&Setup).
destruct(YlHU input ctxt s0 k lower sys post budget ev rec gas D U P ltac:(lia)ltac:(lia)Depth Top Geo Cap Setup)as(Fund&Link).
pose proof(YbOG z x ev rec w gas(YyR post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb7.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QqR.root_credit last ev rec gas).
{ apply(Yj0d entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YjL x ev))as[Quiet|Busy].
- apply(YyR x t _ _ _);[|exact Launch].
exact(YdA9 x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj0f e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:QqR.root_credit e ev rec gas)by(exact(YyR x e _ _ _(f_equal(@Yy _)Frame)Launch)).
exact(YyR e t _ _ _(Yj0g e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YA5 _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (Yn _ _ _ _ _ _ Act Inside)
Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(conj(YyR last h _ _ _ End Final)Link)).
Qed.
End QdZA.

Module QdZB.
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
Import QoJ QaN Qch Qbi Qbr Qag QJ Qaa Qa7 Qc5 Qam QaL QN QT QU Qak QY Qta Qav QQ.
Open Scope N_scope.

Definition open_mark:=Yfe "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)]
(Seq Skip(Seq preparation prepared)).
Example YaxM:prefix_target open_mark[strlit "msg"]Ych=Some root_open.
Proof. reflexivity. Qed.


Local Opaque Ych preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:
FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->
lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->
pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Import QcUZ Qfc QbF.
End QdZB.

Module QdZC.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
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
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdZA QdZ8 Qba QY QaL QqR QaV.




Import QdZB QdYT QdYS QdZ9 QbI Qb7 Qab Qa7 Qat QaE.
Import Parameters.
Import words.
End QdZC.

Module QdZD.

Import QlJ Qdy Qfo QiS QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD QzF QCf Qy5 Qea Qbx QDl QBG QbX Qbu Qzr Qmd QcI QD2 Qaa.

Import QaM Q17 Qzt QaCr QaCs Qpy Qud Q5W Qhu Qe6.

Import Qva QbC QPA QD9 Qcn Qde QaI Qap QcB Qab Qan Qao Qai QaQ Qaj Qau Qjy Qiy QcoA Qpx QwM Qdi Qdn Qaw QEg Qky Qeb QayJ QfF QFy QxJ QbR QjP Qah QbG QiC QQb QaY QaN QQ Qi1 QdN Qfk QmI Qbv QuJ QJ QcW QN Qad Qbp Qbi Qtc Qae QrA QAW QYe Qb31 QQg QhQ Q7F QqP QTo Qmb QaR QdA QcGA QcGI QcGC Qac QdC QJ5 QaC QcG6 QcG9 QcG5 QcGJ QYg Qb3k QTd QbQN Qag QcGK QcGl QNS QZ QY QU QsI QcG8.
Import panSem.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.
Import QCR Qb3M Qaj QiD QMD QTT QcGm QDn Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf QmR Qk6 Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY QHa Qud QwM Qgx QbV QcoC QcoB Qwy QagU QCy QiI QRd QcoD QH0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).

 
Definition range_creation_seat(start mid:S)msg:Prop:=
exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),
(Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YBX mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).

Lemma range_seat_data(start s t:S)msg:
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeoo s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|
exact(YhpC s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(Yhp7 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YIn s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5L s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.

 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->
Ye7 YhT Y1l Yu5 p=false ->
reached QG.entry_call start p en ->Ygm start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn0(strlit "process_message").
Definition before_creation:=outside_names(map strlit
["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:
forallb(cut_entry YhT creation_child_mark before_creation)(functions guestAst)=true/\
Ye7 YhT creation_child_mark before_creation QG.entry_call=true/\
Ye7 YhT creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start creation_body en ->Ygm start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.

Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->
reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->
QJ.entry_call caller(strlit "account_deployable")YD5 deploy ls rt ->
evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
range_creation_seat start mid msg/\memory mid(msg+n2w 48)%w=memory caller(msg+n2w 48)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qau.Yae _ _ _ D)as B.
destruct(Yj0l start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdV _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YH7 start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0k w caller msg ptr Cw Mw(YZP u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Ypq u msg).
{ apply(Ybdl start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YZP u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YLG w caller YdI hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YAO key(Reflected key In)w caller YdI hp fp sp Cw Arena Ordered Pre). }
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
{ pose proof(Yj0m w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y8K u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd0 caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y8J start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTe input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init
(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygm start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpB u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeon u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables
(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpF u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpG u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5L u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj0q input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 48)%w)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)
ltac:(intros a ->;lia)
Incl
ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhp2 caller x bs tx msg fence first eq_refl SenderC)))))))
Below Ax Run Time Room ltac:(intros a ->;lia)
(Yf9 caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.

 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->
reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->
exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YD5 deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeF _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call v)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.

Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,
reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->
QJ.entry_call s(strlit "account_deployable")YD5 p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
memory mid(m+n2w 48)%w=memory s(m+n2w 48)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,
reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body en ->lower<=clock s ->
memory s(m+n2w 48)%w=memory en(m+n2w 48)%w.

Theorem range_deploy_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.

Theorem range_prefix_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdV _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 48)%w=w2n m+48)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj0s input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 48)%w)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QdZD.

Module QdZE.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY.
Local Opaque evaluate Yi guestAst.
Import QYA QdYT QdZD.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yal sys).
Hypothesis Sources:Y9i start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->YWV s ptr.
Proof. intros T R N;exact(proj1(Yj0b start s ptr lower Map Sources(fun z=>Warm z ptr)T(YNZ _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yal sys Yhm wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Ybi s msg 48=Ybi wrapper base 48.
Lemma route_low s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")msg ->YWV s msg/\low s msg) ->
reached Yal sys(YqY(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YUP entry u p C Prefix)as(Slot& ->);apply YbS8 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypq entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p entry u _ msg C Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Ybi,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")m ->YWV s m) ->
reached Yal sys creation_call last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en/\reached Yal sys Yhm en/\Ya en(strlit "msg")msg/\Yj last msg 48=Yj en msg 48.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YNZ _ _ Top _ _ At0)as At.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypq en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 48)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->
reached Yal sys Ye1 s ->Ya s(strlit "msg")msg ->
exists en,clock s<=clock en/\reached Yal sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 48=Yj en msg 48.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YNZ _ _ Top _ _ R0)as R.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Yl6 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Ytx _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0y _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yal sys Ych s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 48=Yj v msg 48)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low,Ybi in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Ybi,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdZE.

Module QdZF.
Import Qc2u.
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
Import QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t QNh QcHI QcC1 QbXE QcBo QaC Qa7 QHa QcHJ QlU QCA Qd0 QY.
Open Scope N_scope.
Local Opaque guestAst Yi.

 
Import QdGL.
Definition range_payload_catalogs {F}(start:state 64 F)lower:=forall sc,
reached QG.entry_call start YcS sc ->lower<=clock sc ->
exists bo arr pl rows n bs c protected,Yk42 start pl/\YMW start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs.

Theorem range_payload_for input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YhsN eligible start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhrq input ctxt s0 k sc(lower+1)D U P Site Time)
as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekL input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y8Y input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhp1 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexi input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yf3 b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YP6 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh9b start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YW1 start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXh input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yak _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yak _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydj Yn5=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj2,b)=(None,bret) ->lower+1<=clock bret ->
(Yf3 b bo arr pl rows n bs ws b/\YjN b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws bret/\YjN bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y13 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkH b Yjl h ->evaluate(Ygr,h)=(None,hret) ->lower+1<=clock hret ->
(Yf3 b bo arr pl rows n bs ws h/\YjN h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws hret/\YjN hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjl h Ygr h).
{ change(reached(Seq Ygr YhJ)h Ygr h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y13 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->lower+1<=clock init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Yhs6 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(Yexw b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo)
by(intros init R;pose proof(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhrr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfG start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yal x ->lower+1<=clock x ->
Yf3 b bo arr pl rows n bs ws x/\YjN x bs bo).
{ intros x Rx Tx.
exact(Yexv start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->Yf3 b bo arr pl rows n bs ws u ->Yf3 b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey3 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yal pre ->lower+1+1<=clock pre ->
YkF bo arr pl rows n bs(fun c=>c=ws)pre ->YjN pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhrv input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(Yqe input ctxt s0 k b(lower+1)D U P Tb Rb)as(pl' &hdr' &bo' &count' &_&Nibble&Front&Payload&_).
unfold Ya in Pl,Payload;rewrite Pl in Payload;injection Payload as<-.
pose proof Cat as((_&_&PlBs&_) &_).
exists bo,arr,pl,rows,n,bs,ws,bo;split;[destruct(OriginBeaconDispatchWorld.beacon_payload_world input ctxt s0 k b(lower+1)pl D U P Rb Tb Pl)as(? & ? & ? &O);exact O|].
split;[exact Wc|split;[lia|split;[exact JB|split;[exact Nibble|split;[exact Front|lia]]]]].
Qed.

Theorem range_payload_package input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->range_payload_catalogs start(lower+1).
Proof.
intros D start U P Res.
refine(range_payload_for input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTB input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhi0 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QdZF.

Module QdZG.

Import QlJ Qdy Qfo QiS QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD QzF QCf Qy5 Qea Qbx QDl QBG QbX Qbu Qzr Qmd QcI QD2 Qaa.

Import QaM Q17 Qzt QaCr QaCs Qpy Qud Q5W Qhu Qe6.

Import Qva QbC QPA QD9 Qcn Qde QaI Qap QcB Qab Qan Qao Qai QaQ Qaj Qau Qjy Qiy QcoA Qpx QwM Qdi Qdn Qaw QEg Qky Qeb QayJ QfF QFy QxJ QbR QjP Qah QbG QiC QQb QaY QaN QQ Qi1 QdN Qfk QmI Qbv QuJ QJ QcW QN Qad Qbp Qbi Qtc Qae QrA QAW QYe Qb31 QQg QhQ Q7F QqP QTo Qmb QaR QdA QcGA QcGI QcGC Qac QdC QJ5 QaC QcG6 QcG9 QcG5 QcGJ QYg Qb3k QTd QbQN Qag QcGK QcGl QNS QZ QY QU QsI QcG8.
Import panSem.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.
Import QCR Qb3M Qaj QiD QMD QTT QcGm QDn Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf QmR Qk6 Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY QHa Qud QwM Qgx QbV QcoC QcoB Qwy QagU QCy QiI QRd QcoD QH0 QdGL QdZF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).

 
Definition YlHV(start s:S)(a:word 64):Prop:=
(forall pl,Yk42 start pl ->w2n pl<=w2n a) /\ 88<=w2n a/\
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n a+24<=w2n bs).
Definition range_creation_seat(start mid:S)msg:Prop:=
exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),
Yk42 start pl/\ (Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YBX mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).

Lemma range_seat_data(start s t:S)msg:
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Origin|].
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeoo s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|
exact(YhpC s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(Yhp7 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YIn s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5L s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.

 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->
Ye7 YhT Y1l Yu5 p=false ->
reached QG.entry_call start p en ->Ygm start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn0(strlit "process_message").
Definition before_creation:=outside_names(map strlit
["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:
forallb(cut_entry YhT creation_child_mark before_creation)(functions guestAst)=true/\
Ye7 YhT creation_child_mark before_creation QG.entry_call=true/\
Ye7 YhT creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start creation_body en ->Ygm start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.

Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->
reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->
QJ.entry_call caller(strlit "account_deployable")YD5 deploy ls rt ->
evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
range_creation_seat start mid msg/\forall a,YlHV start caller a ->memory mid a=memory caller a.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qau.Yae _ _ _ D)as B.
destruct(Yj0l start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdV _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YH7 start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0k w caller msg ptr Cw Mw(YZP u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Origin&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Ypq u msg).
{ apply(Ybdl start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YZP u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YLG w caller YdI hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YAO key(Reflected key In)w caller YdI hp fp sp Cw Arena Ordered Pre). }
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
{ pose proof(Yj0m w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y8K u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yam caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd0 caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y8J start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yak _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTe input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init
(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygm start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpB u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeon u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables
(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpF u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpG u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5L u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
pose proof Regs as(? & ? & ? & ? &_&_&_&BX&XF&FM&_&_&Bkey&_).
destruct(Yj0q input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(YlHV start caller)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)
ltac:(intros a(L&_);exact(L pl Origin))
Incl
ltac:(intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhp2 caller x bs tx msg fence first eq_refl SenderC)))))))
Below Ax Run Time Room ltac:(intros a(_&_&H);specialize(H bs Bkey);lia)
(Yf9 caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact Keep].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[exact Origin|].
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.

 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->
reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->
exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YD5 deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeF _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call v)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.

Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,
reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->
QJ.entry_call s(strlit "account_deployable")YD5 p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->
forall a,YlHV start s a ->memory mid a=memory s a.
Definition range_prefix_returns(start:S)lower:=forall en m s,
reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body en ->lower<=clock s ->
forall a,YlHV start en a ->memory s a=memory en a.

Theorem range_deploy_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.

Theorem range_prefix_returns_sound input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y9i start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdV _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Origin&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_&Bkey&_).
refine(Yj0s input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(YlHV start en)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg).
- intros a(L&_);exact(L pl Origin).
- intros a(_&LowA&HiA);specialize(HiA bs Bkey);exists(n2w 88),(w2n bs+80-88);split;[apply Incl;left;left;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia].
- intros a(_&_&H);specialize(H bs Bkey);lia.
- intros a(_&_&H);specialize(H bs Bkey);lia.
Qed.
End QdZG.

Module QdZH.
Import QcUf QcUL Qd4o QZ Q5W.

Import QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI Qaa.

Import QaM QwM Q17 Qzt QaCr QaCs Qpy Qud QfF QT0 QbC QD2 Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Import asm.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak Qbc QQ QoJ Qbv QbD QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ QcUY Qud QwM Qco4 Qai.

Import Qa7 QcUa QHa.

Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.

Import QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19.

Import QWo Qakf Qh9 Qju QqN QyA Qai Qof Qaa QJ QaL QbI QhA QbY Qep Qba.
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
Import QBu QbU Qwr Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau Qa7 QU Qco5 QhA QHa QWo Qco6 Ql9 Qi2 Qco8 Qco9 QmU Qer Qew QdK Qik QcoE QH0 QcUd QcoF.
Open Scope N_scope.
Import ListNotations.
Import QJt QxV Qd4n QcUf Ql9 QcUY Qud QT0 Qco4 Qfk QaY.
Local Opaque evaluate Yi guestAst.
Import QYA QdYT QdZG.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yal sys).
Hypothesis Sources:Y9i start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcS u ->lower<clock u ->Ya u(strlit "m")ptr ->
exists bo arr pl rows n bs c protected,YMW start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->YWV s ptr.
Proof. intros T R N;exact(proj1(Yj0b start s ptr lower Map Sources(fun z=>Warm z ptr)T(YNZ _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yal sys Yhm wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Context(a:word 64) (Bound:w2n a+8<=w2n base+176)
(Band:forall q u,reached Yal sys q u ->YlHV start u a).
Definition low(s:S)msg:=msg=base/\memory s a=memory wrapper a.
Lemma route_low s ptr:lower<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlGM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")msg ->YWV s msg/\low s msg) ->
reached Yal sys(YqY(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YUP entry u p C Prefix)as(Slot& ->);apply YbS8 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypq entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p entry u _ msg C Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Keep.
unfold low in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yal sys Yhm s ->Ya s(strlit "msg")m ->YWV s m) ->
reached Yal sys creation_call last ->Ya last(strlit "msg")msg ->
exists en,clock last<=clock en/\reached Yal sys Yhm en/\Ya en(strlit "msg")msg/\memory last a=memory en a.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YNZ _ _ Top _ _ At0)as At.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm en creation_call last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by(exact(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Prefix))).
rewrite(proj2 YqO)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 YqO)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJd c)in Bind.
change(child_run YJd c creation_call z)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ b c YbVv(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJd in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Ypq en msg)by(exists hp,fp,sp;auto).
pose proof(route_low en msg ltac:(lia)At0 Me)as Gas.
pose proof(Yd7p en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix a ltac:(rewrite(proj1 Gas);exact Bound))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
specialize(Keep a(Band _ _(Yn _ _ _ _ _ _ At0(YdO _ _ _ _ _ Prefix)))).
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->
reached Yal sys Ye1 s ->Ya s(strlit "msg")msg ->
exists en,clock s<=clock en/\reached Yal sys creation_body en/\Ya en(strlit "msg")msg/\memory s a=memory en a.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykzi start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YNZ _ _ Top _ _ R0)as R.
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Yl6 _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(Ytx _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj0y _ _ _ Path)Time a(Band _ _ R0))as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
exact Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yal sys Ych s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykzj start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Transfer).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:memory en a=memory v a)by(now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Transfer.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdZH.

Module QdZI.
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
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V Qahk QqF QrW Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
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

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 QdD Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QbWY Qcd9 QIW QpN Qug Qca QcHC QZQ QpR QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q9Y Q7z QcC1 QUA Qm8 QT9 QcoG Q53 Q6R QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QQ Qaf QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QtL Qcom Qc5U QcpG Qkx QTM QRd QMx QxN Qev QLW Qdw QIb QIM Qpp QM0 Qc1 Qb0 Qrm QmK Qea QTl.

Import QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.


Import QjY Qc1 QEV Qwt QuB QIM QuX Q2j Qcoq Qcu5 Qcu7 QcsF QcGy QdD Q9Y QMY Qc5U QcuB QdG4 QdG6 QdG7 QdG8 QdGI Qdf QbR Qje QdV Qd7 Qmt Qre Qcr QNB QF7 QmP QJ Qau QaM Qai Qek QaK QQ QG QN QT Qaf Qab Qcz Qav Qdv Qby Qd6 QaS Qq4 QkZ QMB QkI.

Import QcoV Qt2 Q5x Qcgg Qcty Q6O QCA QfP QcoO QQ3 Qcos QcpF.

Import Qcc QcuC QNh QaH Qac Qae QaI Qg6 QlS Qcp QY QU Qbj QjI QeP Qa5 Qang QbOV QaQ QbOW Qbb Qbd QbQ Qb1 Qnl Qic Qas Qad QanR QuS Qana QanT QjS QbOX QdGJ QdGM.
Import QiK Qcov Qv9 Qcot Qb5 Qev QhV Qco QbO Qaq QZ Qan QdE QcB QlK ProtectedGlobal Q3Q Qah Qjb Qh8.
Import QcoN Qb1L Qc2s Qc2W Qc2f Qa2 QcpG QtL Q1j Qrm QWh QUC QCv Qvs Qkx QuY QTl Qlr QdGN QdGO QdGP QdG2 Qcol.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition low_kept(start:S)(cell:word 64)(b u:S):=forall a,Yk4A start a ->w2n a<=w2n cell+16 ->memory u a=memory b a.
Definition low_count(start b u:S)bo arr pl rows n bs cell:=count_state start u bo arr pl rows n bs cell/\low_kept start cell b u.

 
Definition beacon_low_words(start:S)lower:=forall b sys v z cell,reached QG.entry_call start YaV b ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->Yyv YkN b sys ->reached YaV b sysbody sys ->
evaluate(sysbody,sys)=(Some(panSem.Return v),z) ->lower<=clock z ->low_kept start cell b z.
Definition transaction_low_words(start:S)lower:=forall bo arr pl rows n bs cell en last v,YJG start bo arr pl rows n bs cell ->
reached QG.entry_call start Yal en ->evaluate(Yal,en)=(Some(panSem.Return v),last) ->lower<=clock last ->
count_state start en bo arr pl rows n bs cell ->low_kept start cell en last.
Definition beacon_entered(b:S)lower:=exists sys,reached YaV b sysbody sys/\lower<=clock sys.

Lemma low_kept_trans(start b s t:S)cell:low_kept start cell b s ->low_kept start cell s t ->low_kept start cell b t.
Proof. intros A B a L W;exact(eq_trans(B a L W)(A a L W)). Qed.
Lemma low_spot_88(start:S)a:YdL start a ->88<=w2n a.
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
Lemma low_count_ancestor s t:mapped s ->evaluate(YsW,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj4k start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
destruct(Yj4h start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&Lim&Room&Low&Bs).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
intros a _ Hi;exact(proj2(YWW en last bs(n2w 1)a v AtBs Offset Fit ltac:(left;lia)Body)).
Qed.
Lemma low_count_balance_index s t:mapped s ->evaluate(YM4,s)=(None,t) ->V s ->V t.
Proof.
intros M Run Vs;refine(low_count_step s t _ Vs(Yj4j start bo arr pl rows n bs cell BlockLow KeyLo s t M Run(proj1 Vs))).
change YM4 with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
reflexivity.
Qed.

Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YD QG.entry_call start lower.
Hypothesis Saved:YC QG.entry_call start lower.
Lemma low_count_fresh s t:lower<=clock t ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj4l start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t Cut At Run(proj1 Vs))).
destruct(Yj4h start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(q&Hq&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YtI start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&_&_&_&_&Keep).
unfold Yo in H,Hq;rewrite H in Hq;injection Hq as<-.
intros a Lo Hi;exact(Keep a Lo ltac:(lia)).
Qed.
Lemma low_count_decoder s t v:lower<=clock t ->reached QG.entry_call start Ynk s ->
evaluate(Ynk,s)=(Some(panSem.Return v),t) ->V s ->V t.
Proof.
intros Cut At Run Vs;refine(low_count_step s t _ Vs(Yj4m start bo arr pl rows n bs cell BlockLow KeyLo lower Mapped Base Paired Saved s t v Cut At Run(proj1 Vs))).
destruct(Yj4h start bo arr pl rows n bs cell BlockLow KeyLo s(proj1 Vs))as(hp&H&_&Room&_).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeCM start s t lower v hp Mapped Base Paired Saved ltac:(lia)At H ltac:(lia)Run)as(_&_&_&_&Words&_).
intros a Lo Hi;exact(Words a Lo ltac:(lia)).
Qed.
Lemma low_count_transactions s t:
(forall en last v,reached QG.entry_call start Yal en ->
evaluate(Yal,en)=(Some(panSem.Return v),last) ->lower<=clock last ->V en ->V last) ->
reached QG.entry_call start Yek s ->evaluate(Yek,s)=(None,t) ->lower<=clock t ->V s ->V t.
Proof.
intros Tx At Run Cut C.
set(inv:=fun u:S=>mapped u/\V u).
assert(Frame:forall u v,Yl v=Yl u ->inv u ->inv v).
{ intros u v Eq(Mu&Cu);split;[change(mapped(Yl v));now rewrite Eq|exact(low_count_frame u v Mu Eq Cu)]. }
assert(Decode:forall u v ret,reached QG.entry_call start Ynk u ->
evaluate(Ynk,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(low_count_decoder u v ret Time Site Eval Cu)]. }
assert(Body:forall u v ret,reached QG.entry_call start Yal u ->
evaluate(Yal,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu&Cu);split;[exact(YQ _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time Cu)]. }
exact(proj2(YeCJ inv Frame start lower Decode Body s t Mapped At Run Cut
(conj(path_mapped _ _ _ _ Mapped At)C))).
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
Hypothesis Seeds:Yb1 start high.
Hypothesis Txs:Yf4 start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.

Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)). Qed.
Local Lemma U:YD root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YC root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:Ynm start lower.
Proof. exact(YzK input ctxt s0 k high D U0 P0 Seeds). Qed.

 
Lemma beacon_return b ret cell:reached root start YaV b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
evaluate(Yj2,b)=(None,ret) ->lower<=clock ret ->beacon_entered b lower/\low_kept start cell b ret.
Proof.
intros Rb Ws Run Time.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&_&Eq).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(rewrite Eq in Time;exact Time).
pose proof(evaluate_clock _ _ _ _ Body)as Tick.
set(sys:=set_locals ls(dec_clock b))in*.
assert(Rs:reached YaV b sysbody sys).
{ assert(Rc:reached YaV b Yj2 b)by(change YaV with(Seq Yj2 YoU);eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite(proj2 beacon_call_shape)in Rc;eapply reached_child;[exact Rc|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look(YkC _ _ _ _ Run))). }
split;[exists sys;exact(conj Rs(N.le_trans _ _ _ Tm Tick))|].
intros a Spot Le;rewrite Eq;change(memory mid a=memory b a).
exact(BeaconLow b sys rv mid cell Rb Ws ltac:(exists vs,sysbody,ls,rt;exact(conj Vals(conj Look eq_refl)))Rs Body Tm a Spot Le).
Qed.

Lemma witness_room b cell bs:reached root start YaV b ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->beacon_entered b lower ->w2n cell+128<=w2n bs/\Yk48 start(w2n cell+40).
Proof.
intros Rb Ws Bs(sys&Rs&Time).
destruct(Yk4B input ctxt s0 k b sys lower D U P Rb Rs Time)as(w&bs1&lo&hi&Ws1&Bs1&Room&_).
rewrite Ws in Ws1;injection Ws1 as<-;rewrite Bs in Bs1;injection Bs1 as<-.
split;[exact Room|].
intros b1 w1 Rb1 Ww;pose proof(YfG start b b1(proj1 M)Rb Rb1)as<-.
rewrite Ws in Ww;injection Ww as<-;lia.
Qed.

 
Lemma history_entry_low b h hargs ls rt vs:
reached root start YaV b ->QUA.history_cache_origin b h hargs ->reached root start Yjl h ->
extra.OPT_MMAP(eval h)hargs=Some vs ->lookup_code(panSem.code h)(strlit "process_unchecked_system_transaction")vs=Some(sysbody,(ls,rt)) ->clock h<>0 ->
forall v z,evaluate(sysbody,set_locals ls(dec_clock h))=(Some(panSem.Return v),z) ->lower<=clock z ->
let sys:=set_locals ls(dec_clock h)in
reached root start sysbody sys/\beacon_entered b lower/\exists bo arr pl rows n bs cell,Yk3C s0 k b bo arr pl rows n bs cell/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
low_count start b sys bo arr pl rows n bs cell/\low_count start b z bo arr pl rows n bs cell.
Proof.
intros Rb Origin Rh Vals Look Fuel v z Run Cut sys.
destruct(Yi0H input ctxt s0 k lower D U P Systems b h hargs ls rt vs Rb Origin Rh Vals Look Fuel v z Run Cut)
as(Rs&bo&arr&pl&rows&n&bs&cell&Facts&Cs&Cz).
pose proof Facts as(_&Places&_).
pose proof Places as(b1&Rb1&_&Ws&Bs&_).
pose proof(YfG start b b1(proj1 M)Rb Rb1)as<-.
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
exact(Yk49 input ctxt s0 k high D U0 P0 Seeds(Yk46 input ctxt s0 k high D U0 P0 Seeds)
bo arr pl rows n bs cell sys z v Places Rs Run Cut(proj1 Cs)(w2n cell+40)ltac:(lia)Top a(proj1 Spot)ltac:(lia)).
Qed.

End Block.
End QdZI.

Module QdZJ.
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
Import QL1 Qb5 QT Qcc Qai QJ QeW Qaa QN QG Qlr.
Import words.
Import Q6V Qahk QqF QrW Qlr Qanu Qana QuS QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qcc Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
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

Import QaM QNF QKd QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbD QU QaY.

Import Qbx QjY Qaz Qdn QiB Qc1 Qb1 Qca QaV QBs Qu0 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 Qb0W QcSi QaA Ql7 Qjg QhF QBA QY Qks QvT Qbh QDQ QaH QQ QaL Qdk Qe3 Qmb Qab Qbn Qjs Qf8 QJ Qac Qag QZT Q7i QcW Qfc Qaa QN Qad Qbp QcL.
Import Base.
Import Qau Q7i QcSq QiW Qjg Qch QBA Qar QjP QY Qks Qan Qbh QDQ QaN QwM Qa8 QSH Qe3 Qmb Qaf Qcd Qfc Qas Qaz Qbi Qae QU QaG Qak QaK QaE Qat Qg7 Qyh QbZ Qbn QaV QZT Qbp QgN Qdk QvT Qjs QgH QVa QcSr QcSs QcSt QcSz QaA Ql7 QhF QT QZ QbF QaF Qaj Qiy QbI QYo QQ QaL QAn Qab Qai QbnK Qeh Q5q QJ Qac QcSj QcW Qbn8 Qb7 Qaa QN QG Qgy Qad QcL.
Import HostMemory.
Import pan_commonProps.
Import Ql7 QhF QpV QcT3 QcW Qbo Qfd QcT0 QcT4 Qck QYW QcT9 QTN QZn QNF Q4x Qdf QbR Qj5 Qkp Qes Qmt QL1 QND Qfe Qlr Qdq Qb0V Qc8 QL2 Qpf QOv QNV Qd7 QbA QOn Qrx Qje.


Import QcZs Qcah Qp7 Qkt Qvd Qr3 QuN QrT Qb9 Qcai Q8v Qee QVY Qsl QfJ Qcj QMh Q5S QcbQ QcbP QcbO QcbF QcbG Qdr Qv3 QpL QcZv QcbT Qq6 QcbS QcbN Qwv QaS QcbL Qwq QcbK Qwp QcbJ Qv4 QcUu QcbU Qb4y QAb QzO QBE QuM Q5x QeG Qq8 QnJ QaA Qb6 Qfn Q8T QbV Qar QdC Qcc Qfy QeW QrB Q2S Qca5 Qrz Qmq Qiv Qlg QdD Qj1 QkC QkK QcJ Qcf Qfc QhQ QbO Qct Q6X Qwy Q2A QsR Qra QbG Qd0 Qov QaI Qia QV6 QcTV QvL QfT Qcba QcbX QcbY QcbZ QdV QlD QmF QdA Qcbc Qcc0 Qm7.

Import QcZI QMf Qcc7 Q6Q Qie Qcc2 QcZO Qaq Qcc8 QccS QccR Qccc Qccl Qcd2 QLx QcZz QrH QrG Qca7 QcL Q84 QmL QlG Qca3 QrU QqX Qjf Qlq QkO Qcd3 Qcaf Qs9 QcM QcYr QYs Qoi QYt QcTT QH7 QT9 Qcd4 Qu6 QCt QcP1 QL6 QwT Qma Qj6 Qji.

Import Ql9.

Import QL9 Qk1 QN6 Quj QwM Qg7 QgH QPK Qt7 QI2 Qbg Q1l Qiu QbNp Qmi QLE Quh Qxm QgN.

Import QQN Q9U QbM0 Q6a QiW QZL QkT QoB.

Import QPD QCB Q7e Q9T Qm5 QaC Qa8 Q45 QdF Qaz Qby Q1R QnT Q98 QzM QAU Qcw QQx Q4y.




Import QXw Qq0 QdW QbDU QbAT QbAQ QjH Qe8 QbAS Qb7 QqR.

Import Qjt Qa2 Q1g QX7 QwJ QlL QcH QdP QV8 Qj3 Q81 QbPu QLR.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QpQ Qp3 Qq5 QqQ Qj4 Qjy QjU QNg Q6b Qiy QqT.

Import QDx Q2u Q2I QVk.

Import QbT QbDl QUf.


Import QGQ Qrb QwR QwY Qd3 QnO QBk QHS QNm QA5 QtM Qgy QLg.

Import QHT QO6 Q4T Qkn QKL QWo QBR Q9s QCm Qju QUl Qgn QCp QbDc Qjv Qqi Qi8 QEm Q4W QbDd QbDe QbDf QRi QbDg QbDj.

Import Q2p.

Import QbPO Qx9 QH5 QrL QbPd Q7f QbPv.

Import Qxl QvQ Qro QyA QmU Qew Q2z QbPT QbPU QbPV QwL QkA QbPS Qis QjC QjJ QjS QsH QeA Qcn QbPw Qer QoF QuT.

Import QZb Qe3 QXp Q0x QWM QcR QdK QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 QQj Qmp QmD Qxv Qqv QNs QNJ Q89 QoH Qd9 QeC.

Import QoS Qde Qr7 Qep Q3r Qcm QnX Qvf Qwo Qh9 QAC QMS QuA Qy3 Qnc Qqm QJp Qk2 QqA QIT QFQ Qmg Qp8 Qeg QLz QnN QfG Qzn QpB Qqb QtC Qt3 Qqt QoW.



Import QpO.


Import Qhq.


Import Qpt Qce QCI QjB QbX Qrg Qcx QOb QO5 Qd4 Qlc Qfv QaF QdB QJN QVw QBo Q9Z QUy QoR QhB Qc4 QvX Qd1 QeF Qeo Qbq Qn5 QDT QRa QTp QyU Qxx Qrj QakS Qpe QQu Qm0 Q7n Qb9Y QRh Qb9W QU2 QRK QBj QS2 Qb9X QAs Qy8 Qd8 QWx Qpd QUD Qb9d Qhz Q7p.

Import QJB Qpm QpC Qgl QhR QwW QBz Qmd QiG Qog QqM Ql5 Qx7 Qkl Qq7 Qch QcD QBN Qk4 Qbn Qa7 Qbi QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM Qgp QiT QbF QnE QbI QCg Qqa QtD QEr QDF QCq QbZ QoQ Qkg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qas Qa5 Qfi Qcp QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk.

Import QGT QjE Qf5 QBp QoU Qk5 Qbr QkG QEN QbU Qpa QEa Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import QOU QAf Qdg QbB.

Import QFh QdO QqN Qab Qnh Q09 Qsj QsL Qob QzQ Qwc QmV Qb0 QLj QzE Q3N Qyz Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qta Qwr QbS Qa4 QfU Qye QiN Qba Qfa QjQ QCC QQa QbY Qc9 QtP Qyo QpD QDY Q6r Qcy.


Import QaF4 QjD Qor Qda QlN Qbu QVF Qdv Q8r.

Import QeS QnF Qdo QbK.

Import Qgh QlM Qh6 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QfI Qj9 QdY QcX Ql8 Qag Qjm.

Import Qfu Qo5 QoZ Qn3.
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import QnG Qot QpZ Qo1 QaN QlX QoD Qbl Qan Qj2 Qcb QjX QmN QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs QfQ QrR Qkh QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qbe Qyu QxD QbH QyY QzN QAr Qig QbD QdU QsK QoV QaP QcZ QkY QjK Qt6 Qe5 QiS Qzt QeY Qvk.
Import MessageFields Qim.
Import QNk Qll QFo QvU.

Import QV7 Qaf Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt QaG QaK Qat QaE QhP QaZ QaH QY Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 Qmr Qae0 Q0f Qiq Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV QJ Qaa QbL Qbf QAM Qai QaV Qav QoI Q5g Qcz QcO Qjo QGt QkN QSN QSk QKI QIi QwH QnH QTL QN3 QbM Qlx QE0 QDe QP7 Qff Qbz QcA QN4 Qym Qkw QqE QJg QbPx QxX QLn QCi QU3 QCZ QAu QVo.

Import QbPy Qps QnY Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qfb Qb3 Qkm Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a Qacr QQ8 Qzm.

Import BBPc QAt Qzm Qtn Qj8.
Import QUf QCi Qcz QcO.

Import QrY QbPz.
Import BBJump QbQ0 QCs.
Import BBSwap QbQ1.
Import Qr8 QbQ2 Qi5 Qsa QbQ3 Qsb QbQ4 QiR Qqk QbQ5 QbQ6 QbQ7 QUM Qlx QCZ QE0 QTj QoC Q0m.

Import QKL QagK QaqN Quh QaqP QadP QadO Qa9R.



Import QxW QV9 QVu QIu QGi QBl QpC QPs QI8 Qwf Qxq.

Import QIg QNf Qcv QiY QjX QfM QcT Qk8 QWp QbRD QCt QbRE Qcn QBK QyA Qh9 Qix Qnm QlQ Qdn QbC QaY QaM QDk QEW QaK8 QEX QXJ QfW Quj Qiy Ql9 Qjy Qyn QkN.

Import QX0 Qk4 QQt QFo Qgp.

Import Q1G Qnc.

Import Q3j Q0P QQk Q2W QOF Q3G Q2a QbK QYn QX3.


Import QBu Qwr Qsg QxS QGE Qvf Qfa Qta QBW QBX QFt QGd QjQ Qye QiN Qdh.

Import QGx QIs QzB Qxi QqN QdO.


Import Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH Q2P QJA QKS Q3q QTe Qnu Q4a QaS Qmy QYO Q3T Qyy QZ4 Q4l QYC QLE QTJ QDa QLI Qf0 Q2f.

Import QdH QQC QSo Qmw QUU QU7 QSy QVb QSp QAC QA5 QtM Qi8 Qqi QBk QoN QgA Qqx QAY QuA Q8x.


Import QwT Qma Qj6 Qji QcO Qro QW4 QYE QAf Qh7 Qkn Qqm QKE Qrv Qzj QqV QayX QaMf QTG QWx QTp QakF QRK QOe QwB QQ5 QQF QC0 QDz QSR Q93 QS2 Qkk Qsk Qwk.

Import QWN Qy3 QbDZ QbbO QvS QbNi QbrY Qbfr QbiB QU2 QUD QRh QBM QbrZ QyU QBj Q87 Qbro.

Import Q5o Q6B QEk Qb9z Qb9w QzA QAw Q9f QRG Q2e QPV Qy0 QsJ QiP Q9K Q4n Qy8 QbQf QLD Qbi Qe7 QLn QkP Qi4 Qdg Qt4 Qvr Qc4 QjT QbB Qkt QPH QAu Qru Qjk Qiv QmG QDr QzR Q1K Qxf Qke QqH QXV Q6W Qr2 QwP QwH QMa QWY QCN Qgw Qj8 Qff QtZ QbP Qu5 QVE QwN.
Import Q3H BBCopy.
Import QSW Qyx Qyr QWE QQZ Qqn Qkw.

Import Qpm Qnk QcA QgL Q6P Qsu QpW Qsz QeI Qgr QaI Qmc QkE Qas QWR QgF Qjl Qfb Qid QjA Qb3 Qkb QdX Q1p QGL QIQ QVN QMM Q3y QfY Qn2.
Import QnY BBPc Q6Y Q60 QpS QnH Qx9 QQT Q1q QAt Qcu QuP QpI Qil Qe4 QoP Qjj QSX QOl QWf Q7c.
Import Qbrl Qw1 QkR Q8V QVd Qwg QbQJ Qa9e Qbrd Qyg Q2t QA9 Qbre Qd9 QbY Qjv Qwj QF9 QFR.

Import QbO Qbv Qai QbH QmA QYB QgV QjW Qde QNo QgS QY8 Qco Qjw Qgj Qc6 Qdp Qjn QZl Qdb QA4 QvJ QmW QcI Qzo Qaj Qau Q0t Qpx Qi1 Qfc Qvn Qeh Qmb QNE QJ7 QyC QnP Q0e Q5p QdG Qdk Qrq QSU QbQ QPJ QrA QTh QTk QE7 Qf8 QEg Q15 Qfu Qaab Qky QbD Qbl QL8 Qn4 QiB QgB QO8 QZX QtT QBJ Qbo Qo0 QdI Qabv QcN QeT QVW QcC Qqr Qlt QhR QgD Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qcp QhE Qacw QeP Qbj QkB QDO Qd3 QFZ QBF QaK Qpe Q7V QN5 QUw QdT QRn QaG.

Import Qcd5 Qb8W Qcd6 QOt Qb8V QbQI Ql5 Q7R Q6z QHJ Q2g Qan Qbfw Qbrq Qbrf Qbrg Qt7.

Import QpO QJB QcK.

Import Qbra Qbrb Qbfs Q83 Qbi9 QUF Q99 QbR QfN QbM Qn5 QJN QbQt QOb Qb9q QUL QcZa QcZb QeN Qba Qgn Qd8 QcZZ QcZe Qm0 QvX Qrj Qxx QRa Qpd Qcg QwY QUs QbbN Qbrp Qbrc QcZf Qbft QcQd QbT QbQ8 Q7a Q5J Qb6 QHg Qqp Qb8 QcZ QcZc QcQ3 Qkm Q7b QcQR QcQU Q82 QcQ4 Q3a Qaz Qct Qfv QRv Qkz QaQ Q4A QjD QQO Q8s QZq QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa QOQ Q75 QdP QhT QpP Qxw QRM QQz QGX QEz Qoy QaC QkU Qar QaH QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qi3 Qjq.
Import QcW ProtectedGlobal.
Import QdB Qf4 Qkr QkD QdL Qe2 Qa8 QeZ Qlu Qj7 Qd4.
Import Qui Qgl QjR QkW QkF Qa3 Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QbAX Q78 Q9e QMu QhT QRb.

Import QbQS QQF QPh.


Import QSR QDz QBj Qd8 Qqg QQ5 QE9 Ql3 QiY QfO Qcq QaS QHY.

Import QkF QcW QdB Qlu Qf4 QjR QeF Qkf Qj7 QkW Qd4 QiV.
Import Qui QpU Que RunInvCont.
Import Qon Qum Qh2 Qtb.




Import QEO QBy QbO QFj Qdx QcG QcY Qcs Qft QHz QDR QG4 QHm Qxz QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 QaM Qva Qbl Qt1 Qdp Qih QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qq2 QfW Qdu QfC QEd QDC QbE QgN QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf QsS QyZ QC3 Qh8 QD4 QEx QGM Qdt Qgw QsK QoV Qpr QkY QbZ Qmp Qd9 QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QvU.
Import QAH QB3 QEC QF4 QGo LowCells QGr QGs QF5 QF8 QiU.
Import QFE QGF QFy Qi1 QAW QG3 Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qb1 Qaz QgZ Qfd Qkd QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR QiM QCr Qwk QCQ Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 Qdb Qfs Qf1 Qa7 QcT QbQ QdS QeK Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht Qg4 QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qf7 Qgg Qj0 QgK QlK QdE QuS QHG QnS QG9 Qv2 Qh3 QHE QIh QIx QIa QJq QJX QIO QJw QJy QJY QJz QJ9 Qnd QKk QJx QJW QJ3 Qmi QJi QJh QJV QiT Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QdY Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QyX QjW Qw0 QxT QfM Qyu QxD QyY QzN QAr QIm QIt QID QkQ QIv QI4 QJ4 Qi2 QJE QKi Qb7 QgH Qfa Qc5 QcI QlR Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj QI6 QIy Qp8 QKb Qgq Qyi Qul QKB QJF QIY QH2 QHO QHb QGn QHx Qtw Qow QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ Qjp QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qm9 QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QAK QDp QDD QDE QDL QDc QDd QKF.

Import Qx8 Qxt QwX QuC QFU QKN QKu Qqh Qor QqD QKl QE2 QGc QKc QKU QxC QH4 Qos QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QzP QKR QKX QJH QK7 QEI QLc QKY Qkq Qdj QoT QsT Qm4 QdM Qlw Qej Qec Qqu.

Import QAE QiZ QdI QjV.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD QcA Qc0 ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT.

Import Qde Qcn QrV Qau.



Import Q8g Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk QaV QbQl QbQn Q29 QuU Qnm Qab QaJ Qdn QbC Qaj QpG Qqc Qah Qce QkB QQa QyA QaJs QlQ QU Qvg.

Import QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU QxI Qam QxO Qgu Qag QEW QOa QbF.

Import Qpt Qbu QbX Qrg QDk Qkn QSx QCI QadJ QaU Qji QbI Qay Qdh Qac QaD QbL QeZ Qd1 QnV Qjo Qep Qps Qy8 Qb4 Qat QaE QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe QT QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qbi QaP Qak QaG QqA QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 QL0 Quj Qda QLS Qbz Qj6 Q0m QcO Qcm QiN QAY QwT Q3k QbKl QjD QRn Q6B Qcd7 Qcd8 Qbn Qh7 QZ QbP Qqi Qjv Qgn Qi8 QbrF Qnp Qga QcZ Qyn QbrG Qqp Qap Qae Qb3 Qqx Qcg QfA Qdg QY QgA Qc4 QaX Qbe QbY QaF QbB Qa4 QaL QJ Qba QbrH Qr9 Q5o QJR Qw1 Q4O QeC QuT QAi Q0n Qai Qer Qew QdK Qaa QN QZr QwO QBQ QjM QG Qil QlU.

Import QrL Qah QbZ Qda Qci QdO Qd9 Qce Qjt QlN QjU QmU QqQ Qiy QoB Qq5 QbI QaU QbT Qns Qdk Qk1 Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qs2 Qua QjM QvK Qu7 QpI Qil Quk Qvh Qvc QtU QvM QvO QvR Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QT QoP Qtj.

Import Qtt.

Import QU Qar QG QN QaL QJ QaX Qbm Qbe Qnt QbM Qav Qcz QcO Qaa QlT Qo3 Qid Qlc QdH QaF Qb3 QkM Qd3 QY QaJ QZ Qac Qab Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qaj Qau QQ Qai Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QBQ Q1r.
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
Import Qk0 QkN QmY QuT QvQ QjC Qt4 Qvr Qb5f QAi QPB QeA QjT Qcn QjS QjJ Qyb QwL Qis QwO QjM Qxl Qru Qwo Qnh QuP Qil Q7j QCV Qri Qcdg QQE QCy QNU.



Import QcJU QcJN Qcdq Qcdi QyG.


Import Qjk QJl Q1r QrQ QhA Qw1 Q52 Qcnx Qcny Qcnz Qco0 Qwi Qco1 Qco2 QkR Qcnw Q4O Qco3 QH0 QJt.

Import QcYW QbM Qpu QPH Qfn QaA QeC QfY QiF Qb8 QhB QdC Qh0 QaJ QaX Qbe QoH Qa4 Qcm Qcu Qer Qew QdK QtQ QuG Qov Qjf Qso QqW QuQ Qu8 QkC Qcy QaR Qct QtO Qe4 Qsv Qq6 QrS QrT QfA QcQ1 Q7h Qzg QHC Qs6 Qid QcQt Q5n Qiv QiN Qjv Qdg Qkm QaE QlZ QoN QbP Qba QnY Qat Qc4 QMk QoM QLB QsR Qv0 Q2S Qmq Qra QcVg QV6 Q2A Qp7 Qwy Qd0 Qlg QMf QbG Qd1 QcZF QbY QcVE Qtx QZH QeN Qj6 Qcx Qix QoR Qv8 QlD QrG Qm7 Qia QrH.
Import BBCopy.
Import Qe7 Qr3 Qlq QuV QrB QjL Qga Qhl QbB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm QcO Qkt QkO Qv5 Qv1 Qwa QuI Quv Qur Qut QCM Qant Q49 Q6L Qie Qj1 QkK QcJ QhQ QL2 Q9g Qgx Qcd4.


Import QRr QLh QbXE QcBo Qc2u QTM QbWY Qcd9 QIW QpN Qug QIb Qca QcHC QZQ QLW QpR Qpp QqU QWP Qaz QcHF QcHJ QSE Qlr Q9a Q6O Qc2t Q4B QFP QcH7 QlU Qcdr QiK QHa Qzk Qcdv Qcdu QXF Qcf Q7z QcC1 QUA Qm8 QT9 QcoG Q53 Q6R QTl QM0 QcoH QcoI QcoJ QkG.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QmL QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.

Import Qby Qa1 QaT Qaj Qau QaB.


Import QgB.

Import QcB.

Import QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QVP QVI QZR QMJ Q00 Q0M Qh8 Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QoG Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qol Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcdz Qoi Qq8 QLx QnJ QeG QZE QaL QaF Qv9 QcoN Qb1L QCA QfP QNh QcoO Q1j QQ3 Qcos Qvs QtL Qcom Qkx Qcu5 Qcu7 QcsF QcGy QdD Q9Y QMY Qc5U Qcty QcuB QcuC QdG4 QdG6 QdG7 QdG8 QdGI.
Import QdG7.TopKept QdG8.TopOpusRangeRequestReturn.

Import QbXE QcBo Qc2u QIZ QbWY QL2 Qdw Qc2y QcoG Q6R QND QcM Qq8 Qb9 Qcj Qa1 QaV Q6X Qc23 QaD0 QbO Qau Qlr Qcc QNh.

Import QdG7 QdGY QdGZ QdGc QdGP QdZI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem beacon_low_words_hold input ctxt s0 k high:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->beacon_low_words start(high+1).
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
destruct(Yhov input ctxt s0 k b sys(high+1)D Rb Site Tsys U P)
as(bo&arr&pl&rows&n&bs&ws&Ws&Pl&Sw&Low&Cat).
rewrite Wn in Ws;injection Ws as<-.
destruct(YhTP input ctxt s0 k b sys(high+1)bo arr pl rows n bs cell D Rb Pl Root Entry Tsys U P Cat Sw Low)
as(_&Frame&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YyP b sys bo arr pl rows n bs cell Mb Frame Cat)as Prior.
pose proof(proj1(proj1 Prior))as Bs.
assert(Gs:globals sys=globals b)by exact(f_equal(fun st:state 64 HostMemory.HostMemory=>globals st)Frame).
assert(Ready:system_entry_ready start sys).
{ destruct(Yj1M input ctxt s0 k sys(high+1)D U P Root Tsys)as(b1&first&B1&F1&Fr1&Rd&_).
pose proof(YfG start b b1(proj1 M)Rb B1)as<-.
destruct Rd as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&Ent1&Key1&Fit1&Same1).
assert(Eq:Yl sys=Yl first)by exact(eq_trans Frame(eq_sym Fr1)).
exists bo1,arr1,pl1,rows1,n1,bs1,c1.
split;[exact(YyP first sys bo1 arr1 pl1 rows1 n1 bs1 c1(path_mapped _ _ _ _ Mb F1)Eq Cat1)|].
split;[|exact(conj Key1(conj Fit1 Same1))].
change(YdV start(Yl sys)bs1 arr1);rewrite Eq;exact Ent1. }
destruct(Yj1Y input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys Ready)as(_&Seed&Index).
pose proof(Index bs Bs)as Link.
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct Ready as(bo1&arr1&pl1&rows1&n1&bs1&c1&Cat1&_&Key1&_).
pose proof(proj1(proj1 Cat1))as Bs1;rewrite Bs in Bs1;injection Bs1 as<-;exact Key1. }
assert(Bsb:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by exact(proj1(proj1 Cat)).
assert(Cache:YdV start sys bs arr).
{ change(YdV start(Yl sys)bs arr);rewrite Frame.
exact(YiO6 input ctxt s0 k b sys(high+1)bs arr D U P Rb Site Tsys Bsb). }
pose proof(Yk4g input ctxt s0 k b sys(high+1)D U P Rb Site Frame Tsys)as Miss.
destruct(QL1.placed_cache_at_beacon input ctxt s0 k sys(high+1)D Root Tsys U P)
as(b0&hp&w0&bs0&bo0&item&At0&_&H&_&Bs0&Early&_&Held&_).
pose proof(YfG start b b0(proj1 M)Rb At0)as<-.
rewrite Bsb in Bs0;injection Bs0 as<-.
pose proof Held as(W0& (_&Ptr0) &_&Above&R0).
rewrite Wn in W0;injection W0 as<-.
assert(Live:forall w q,YaC sys w q ->q=item).
{ intros w q L;change(YaC(Yl sys)w q)in L;rewrite Frame in L;change(YaC b w q)in L.
destruct L as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Wn in W;injection W as<-.
refine(Ya7 b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
rewrite Ptr0 in Ptr;now injection Ptr. }
destruct(Yk4B input ctxt s0 k b sys(high+1)D U P Rb Site Tsys)
as(w1&bs1&_&_&W1&Bs1&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Bsb in Bs1;injection Bs1 as<-.
set(top:=w2n cell+40).
assert(TopBs:top<=w2n bs)by(unfold top;lia).
assert(TopSys:Yk3I sys top)by(intros w q L;rewrite(Live w q L);unfold top;lia).
assert(TopWs:forall w,FLOOKUP(globals sys)(strlit "ws")=Some(ValWord w) ->top<=w2n w+40).
{ intros w Now;rewrite Gs,Wn in Now;injection Now as<-;unfold top;lia. }
assert(Order:forall key,FLOOKUP(globals sys)YbA=Some(ValWord key) ->forall w q,YaC sys w q ->YiV bs key q).
{ intros key _ w q L c len Seg;rewrite(Live w q L)in Seg;left;exact(Early c len Seg). }
pose proof(Yk4f input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv top
D Rb Pl Site U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Low Miss Seeds Link Seed Order)as Kept.
destruct(YW1 start b(high+1)M(Yae _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&_).
destruct(YXh input ctxt s0 k(high+1)D U P before Rbefore
ltac:(pose proof(YaE _ _ _ _ ToB);lia))as(be&hpe&Be&_).
rewrite Be in BeB.
pose proof(YhTB input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)as Band.
destruct(Yk4i top input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b(high+1)bo arr pl rows n bs cell be D U P Rb Tb Cat BeB Entry Root)
TopBs TopWs)as(_&_& (_&Join&_& (en&mark&Seen&Inc&Words)) &_).
pose proof(YP _ _(proj1 M)_ _ Root)as Csys.
assert(After:forall e,reached sysbody sys Yfc e ->
forall a,w2n YG<=w2n a ->Ybc start a ->w2n a+24<=top ->memory fin a=memory e a).
{ destruct Join as(e1&m1&last&packet&tx&log&buf&dir&floor&msg&fence&tab&stop&Seen1&Out&Inc1&Mark&Exit&Geo&_&Pk&_).
pose proof(YF3 sys e1 en Csys Seen1 Seen)as ->.
rewrite Inc in Inc1;injection Inc1 as<-.
intros e At a Sa Na Fa.
pose proof(YF3 sys e en Csys At Seen)as ->.
assert(Visit:reached sysbody sys YoH mark)by(eapply reached_child;[exact Seen|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhE _ _ _ _ Inc);exact Out).
assert(Ends:high+1<=clock last).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Mark in T;cbn[snd]in T;exact(N.le_trans _ _ _ Cut T). }
refine(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Exit:memory fin a=memory last a)_).
refine(eq_trans _(Words a(or_intror(conj Fa(conj Sa Na))))).
refine(YhRM start mark last(high+1)packet a rv M(Yae _ _ _ D)U P
(Yn _ _ _ _ _ _ Root Visit)OutM _ Ends Mark).
pose proof Prior as(_& (_&_&_&_&_&_&_&_&_&_&_&_&_&BoArr&_) &_);lia. }
intros a(Spot&_)Aw.
refine(eq_trans _(f_equal(fun st:state 64 HostMemory.HostMemory=>memory st a)Frame:memory sys a=memory b a)).
refine(Yk3t input ctxt s0 k b sys fin(high+1)bs pl rows n bo arr cell rv top
D Rb Pl Root Site U P Cut Run Prior KeyLo Kept(ex_intro _ en Seen)After a Spot ltac:(unfold top;lia)ltac:(unfold top in TopBs;lia)).
Qed.
End QdZJ.

Module QdZK.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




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
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QAl QuY Qctw Qd0j QdA QaR QcJ Qaq.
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
Import QgZ QeE Qah Qau QaJ QaT Qaj QcY Qdx Qmz QaC Qca Qbk QbBm QcJp QQ Qc8 Qaf QJ QaI QN QG Qaz Qby QbBl Qae Qt4.

 
Definition YlHW(owns:word 64->N->Prop)(bs b:word 64)(len:N):Prop:=
owns b len \/(88<=w2n b/\24<=len/\w2n b+len<=w2n bs+80).
Lemma YlHX {F}(s:state 64 F)bs tx msg fence first owns:owns(n2w 88:word 64)(w2n bs+80-88) ->
Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first(YlHW owns bs).
Proof.
intros Area(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|(Lo0&Wd&Hi)]Piece;[exact(Away b len c k Owner Piece)|].
pose proof(Away _ _ c k Area Piece)as Gap.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Gap;destruct Gap;[left;lia|right;lia].
- intros b len[O|(Lo0&Wd&Hi)];[exact(Bounds b len O)|pose proof(Bounds _ _ Area)as(_&_&End);change(w2n(n2w 88:word 64))with 88 in End;lia].
Qed.
Lemma YlHY k owns bs key:Yb5 k owns key ->Yb5 k(YlHW owns bs)key.
Proof. intros(Fit&Own);split;[exact Fit|intros a Q;destruct(Own a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. Qed.
Example driver_after_init_checked:Ye7 Yd3 YeYT YeYS driver=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YlHZ input ctxt s0 k(s:state 64 HostMemory.HostMemory)bs log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start Site Bs Jn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&_).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init driver_after_init_checked Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAH start st M(Yae _ _ _ D)Visit)as(buf&log0&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
destruct journal_globals_fixed as[J0 _];destruct J0 as[Stable All].
rewrite(proj2(Yak _ _ All _ _ _ _ Cs Stable From)),J in Jn;injection Jn as<-;exact Pre.
Qed.
Theorem YlHa input ctxt s0 k c(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start c ->YC QG.entry_call start c ->
Yb1 start c ->Yqy start c ->
reached QG.entry_call start driver s ->c+1<=clock s ->~YnR s ->YqX s c ->
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
forall W:word 64->N->Prop,(forall b len,W b len ->YdL start b/\88<=w2n b/\24<=len/\w2n b+len<=w2n bs) ->Ygj W s ->
forall x,QbB.driver_prefix s x ->Yao Yar x=true ->c<clock x ->
forall b len a,W b len ->YB b len a ->memory x a=memory s a.
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof H10 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
exists bs;split;[exact Bs|];intros W Reg ClearW.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(KeyBo:w2n(YE bs)+64<=w2n log+QaC.YJ).
{ pose proof(proj1(H9 _(Qcm.YaxJ s)))as Jn;change(FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))in Jn.
pose proof(YlHZ input ctxt s0 k s bs log D At Bs Jn);lia. }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
destruct Init as((Heap&Links) &Placed).
pose proof(YV3 s c
(fun s:state 64 HostMemory.HostMemory=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first(YlHW owns bs)packet(w2n stop-w2n packet) /\Yaw s) /\Ycj s)Meter)as Fuel.
refine(YjLO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(YlHW owns bs)sel W input ctxt s0 k s c
D U P Seeds Code At H1 H2 H3 H4 H5 _ H7 H8 H9(YlHX s bs tx msg fence first owns Area H10)_ H12 H13 H14 H15(or_introl H16)H17 _ H19
Fuel Nib Under _ _ Cover ClearSel _ Sizes KeyBo _ ClearW).
- intros x len M;left;exact(H6 x len M).
- intros key K;exact(YlHY 20 owns bs key(H11 key K)).
- intros ev Ev;destruct(H18 ev Ev)as(cu&ta&A1&A2&A3&A4);exists cu,ta;exact(conj A1(conj A2(conj A3(YlHY 20 owns bs ta A4)))).
- intros b len M;left;exact(SubR b len M).
- exact(conj(conj(conj(YlHX s bs tx msg fence first owns Area(proj1 Heap))(proj2 Heap))Links)Placed).
- intros p len M;left;exact(Incl p len M).
- intros b len M;destruct(Reg b len M)as(R1&R2&R3&R4);split;[right;repeat split;[exact R2|exact R3|lia]|split;[exact R3|right;exact(conj R1 R4)]].
Qed.
End QdZK.

Module QdZL.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O QfK QBa Qdz QfB QcN Qlt QeT Qqr QhN QpF Qg0 QZ Qad QaH Qae QY Qa1 QfE QaEe QaEf Qbc Q3F QaO Qsw Qex Qcb Qul QaEh.
 
Definition YlHb(order:word 64)(cap:N):N:=w2n order+(cap+1)*8.
Lemma YlHc {F}(s t:state 64 F)tab keys nodes order cap rows(top:word 64):
YKP s tab keys nodes order cap rows ->YlHb order cap<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->
YKP t tab keys nodes order cap rows.
Proof.
unfold YlHb;intros Index Top Dom Endian Keep.
set(u:=set_memory(fun a=>if w2n a+8<=?w2n top then memory t a else memory s a)s).
assert(Low:forall a,w2n a+8<=w2n top ->memory u a=memory t a).
{ intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory t a).
rewrite(proj2(N.leb_le _ _)La);reflexivity. }
assert(Iu:YKP u tab keys nodes order cap rows).
{ apply(Ybmo s u tab keys nodes order cap rows Index eq_refl eq_refl).
intros a La;change((if w2n a+8<=?w2n top then memory t a else memory s a)=memory s a).
destruct(N.leb_spec(w2n a+8)(w2n top));[apply Keep;assumption|reflexivity]. }
assert(U1:memaddrs t=memaddrs u)by exact Dom;assert(U2:be t=be u)by exact Endian.
clearbody u.
assert(Du:memaddrs t=memaddrs u/\be t=be u ->YKP t tab keys nodes order cap rows).
{ intros(Dom' &En');destruct Iu as[(Rows&Empty&Lay)|(pos&next&Ready&Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay))as(Lo&R&Hi).
pose proof(proj1(proj2(proj1 Lay)))as K1;pose proof(proj1(proj2(proj2(proj1 Lay))))as K2.
assert(Header:forall off,off<88 ->Yj t tab off=Yj u tab off).
{ intros off O;unfold Yj;symmetry;apply Low;rewrite Yq by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold Yd6;rewrite Header by lia;exact Empty|].
apply(Ybc5 u t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Lay].
intros off w Small _(D&V);split;[rewrite Dom';exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(Ybmg u t tab keys nodes order 32 32 cap pos next top 18446744073709551616 Ready);[left;unfold YbYx;lia| |exact Dom'|exact En'].
intros a[Good|Bad];[symmetry;apply Low;exact Good|exfalso;pose proof(w2n_lt a)as B;change(w2n a<18446744073709551616)in B;lia]. }
apply Du;split;assumption.
Qed.
End QdZL.

Module QdZM.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.

Import QoW Qwf Qa0F QBr QxH QcV QbS QpD QxA QdLC QdLB.

Import IRBackCapDecoderItems(YkRZ).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
 
Definition read_cost:N:=340.
Definition short_read:spec:=fun vs w kx kr=>match vs with[_;panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->kr v w' k|_=>False end.
Definition header_cost:N:=440.
Definition header_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\
forall h b f w' k,k<=header_cost ->YBV p ->YPj len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k
|_=>False end.
Lemma sub_op(a b:word 64):wordLang.word_op asm.Sub[a;b]=Some(a-b)%w.
Proof. reflexivity. Qed.
Ltac visit:=repeat first[progress walk|progress rewrite sub_op|progress unfold fails,short_read,header_spec|match goal with|- match wordLang.word_sh ?a ?b ?c with _=>_ end=>destruct(wordLang.word_sh a b c)end].
Section Reads.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma fail_lookup:FLOOKUP Yi(strlit "rlp_fail")=Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fail_ok:spec_ok(strlit "rlp_fail") (fails 10).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)fail_lookup eq_refl);intros vs w kx kr Sh Hx.
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_fail;open_step;walk;apply Hx;unfold after;lia.
Qed.
Lemma read_lookup:FLOOKUP Yi(strlit "rlp_read_length")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition read_table:specs:=[(strlit "rlp_fail",fails 10)].
Lemma read_table_ok:@specs_ok F read_table.
Proof. apply specs_cons;[exact fail_ok|apply specs_nil]. Qed.
Definition reading(n:word 64) (l:env) (_:world) (a:N):Prop:=exists p v c,
l=[(strlit "i",ValWord c);(strlit "v",ValWord v);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=w2n n/\a<=80+30*w2n c.
Theorem read_ok:spec_ok(strlit "rlp_read_length")short_read.
Proof.
apply(body_ok F read_table 20 _ _ _ _ _ read_table_ok read_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Le&Hx&Hr).
unfold guestFn_rlp_read_length;open_step;unfold read_table;visit;unfold after,read_cost in*;try solve[apply Hx;lia].
all:apply(Yfk(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YkRW;pose proof(Ymu n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) ->
(forall h b f w' k,k<=header_cost ->YBV p ->YPj len h b ->(f=n2w 0 \/0<w2n h) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->
goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr.
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try solve[apply Hx;lia].
all:try(intros;apply Hx;lia).
all:tests;numbers.
all:try(intros;apply Hx;lia).
all:try lia.
all:apply Hr;[lia|assumption|numbers;lia|].
all:first[left;reflexivity|right;numbers;lia].
Qed.
Theorem header_ok:spec_ok(strlit "rlp_item_header")header_spec.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _ header_table_ok header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
exact(header_goes p len w kx kr Hx Hr).
Qed.
Theorem header_price:@Ycm F YI(Yh guestFn_rlp_item_header)header_cost.
Proof.
refine(Ytw F header_table 40 _[strlit "p";strlit "len"]_ header_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(header_goes a b w);intros;assumption| |]| |].
all:unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;visit;unfold after,read_cost,header_cost in*;try lia.
Qed.
End Reads.

Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation YbL:=(@Qc9.YbL F).
 
Lemma set_price m f n:@Yds F(YaX m) ->(forall ps p sh,FLOOKUP Yi f=Some(ps,(p,sh)) ->@Ycm F YI p n) ->
@Yds F(YaX(m|+ (f,n))).
Proof.
intros S B g ps p sh n0 L P;unfold YaX in P;rewrite FLOOKUP_UPDATE in P;destruct(decide _)as[<-|D];[injection P as<-;exact(B _ _ _ L)|exact(S _ _ _ _ _ L P)].
Qed.
Definition walk_table:=affine_prices 0|+ (strlit "rlp_item_header",header_cost).
Lemma walk_table_ok:@Yds F(YaX walk_table).
Proof. apply set_price;[exact(Y8S 0)|intros ps p sh L;rewrite header_lookup in L;injection L as _<- _;exact(header_price F)]. Qed.
Definition walk_step:N:=573.
Example walk_step_checked:match YdJ(YaX walk_table) (snd Yul)with Some n=>n<=?walk_step|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_step_price:@Ycm F YI(snd Yul)walk_step.
Proof.
pose proof walk_step_checked as Q;destruct(YdJ(YaX walk_table) (snd Yul))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye6 _ walk_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.

Lemma handled_call_args dst tag key h f args price handler(s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->YbL(set_locals ls(dec_clock s))p price) ->
@Ycm F YI h handler ->
YbL s(panLang.Call(Some(dst,Some(tag,(key,h))))f args) (YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(paid vs body ls ret eq_refl L res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local key v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaN YI h entry)as[z H];rewrite H in W;
pose proof(catch entry _ _ _ mid E good H)end. injection W as<-;lia.
Qed.
Lemma bound_call_args key sh f args tail a b(s:state 64 F):mapped s ->
(forall vs p ls ret,OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(p,(ls,ret)) ->YbL(set_locals ls(dec_clock s))p a) ->
(forall v(u:state 64 F),mapped u ->YbL(set_var key v(set_locals(locals s)u))tail b) ->
YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
rewrite(proj1 M)in W,E;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);
destruct(YaN YI callee_body entry)as[j J];rewrite J in W;
pose proof(call vs body ls ret eq_refl L res u j R ok J)as body_bound;
pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaN YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;
pose proof(cont _ u mid o final z T good H)end.
injection W as<-;lia.
Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma walker_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_body f(vs:list(panSem.v 64))p ls ret ps q sh:lookup_code Yi f vs=Some(p,(ls,ret)) ->FLOOKUP Yi f=Some(ps,(q,sh)) ->p=q/\ls=FEMPTY|++ZIP(map fst ps,vs).
Proof. intros L D;unfold lookup_code in L;rewrite D in L;match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _;split;reflexivity|discriminate L]end. Qed.
Definition validate_steps size:N:=674+1154*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
YbL s(Yh guestFn_rlp_validate_items) (validate_steps(Ypl(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ypl(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- YbL _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>
assert(W:YbL s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YI(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YI c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(Ye6(YaX YaKm)YaKn(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGU p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work walk_step _ p len walk_step_price);[exact Mu|reflexivity|reflexivity].
*apply(Ye6(YaX YaKm)YaKn(YaKl(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(Ye6(YaX YaKm)YaKn _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YI in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ypl(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply YkPI.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|exact(Hr _ _ _ I)].
Qed.
 
Definition total_base:N:=470.
Definition total_rate:N:=1154.
Definition total_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ypl(w2n p)0(w2n len) ->kx k) /\
forall t w' k,YBV p ->1<=w2n t ->w2n t<=w2n len ->k<=total_base+total_rate*Ypl(w2n p)0(w2n t) ->kr(ValWord t)w' k
|_=>False end.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ypl(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
Lemma el_values(a b c:panSem.v 64):EL 0[a;b;c]=a/\EL 1[a;b;c]=b/\EL 2[a;b;c]=c.
Proof. repeat split. Qed.


Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma item_span(p len h b:word 64):YPj len h b ->
w2n(h+b)%w=w2n h+w2n b/\1<=w2n h+w2n b/\w2n h+w2n b<=w2n len/\
Ypl(w2n(p+h)%w)0(w2n b)<=Ypl(w2n p)0(w2n h+w2n b) /\Ypl(w2n p)0(w2n h+w2n b)<=Ypl(w2n p)0(w2n len).
Proof.
intros[A B];pose proof(Ymu len);pose proof(Ymu p);split;[apply sum_value;lia|split;[lia|split;[exact B|split]]].
- eapply N.le_trans;[apply YkRZ;unfold wrap in*;lia|apply YkRO;lia].
- apply YkRO;lia.
Qed.
Lemma YlHd(p len h b:word 64):YPj len h b ->YBV p ->0<w2n h ->
Ypl(w2n(p+h)%w)0(w2n b)+1<=Ypl(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Pos;pose proof(Ymu len);pose proof(Ymu p).
pose proof(YkRZ p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkRP p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkRN(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(YkRO(w2n p) (w2n h) (w2n h+w2n b)1(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YPj _ ?h ?b,In:YBV _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlHd p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YPj _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
 
Definition count_base:N:=560.
Definition count_rate:N:=1644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ypl(w2n p)0(w2n len)) ->kx k) /\
forall n w' k,w2n n<=Ypl(w2n p)0(w2n len) ->k<=count_steps(Ypl(w2n p)0(w2n len)) ->kr(ValWord n)w' k
|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,
l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n o<=w2n len/\w2n c<=Ypl(w2n p)0(w2n o) /\a<=20+count_rate*Ypl(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YBV(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ypl(w2n p)0(w2n o) ->
w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\
Ypl(w2n p)0(w2n o)+1<=Ypl(w2n p)0(w2n o+w2n t) /\
Ypl(w2n p)0(w2n o)+Ypl(w2n(p+o)%w)0(w2n t)<=Ypl(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ymu len);pose proof(Ymu p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkRP p o B);pose proof(YkRZ p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkRN(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YkRO(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YkPJ c(n2w 1))as S1;rewrite Y3a in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
count_spec[ValWord p;ValWord len]w kx kr ->
goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Yfk(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YkRO(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YBV _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YkRO(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkRZ p o(w2n(len-o)%w))as R;pose proof(Ymu p);pose proof(Ymu len);rewrite sub_value in*by lia;
specialize(R ltac:(unfold wrap in*;lia));pose proof(YkRN(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;
replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZM.

Module QdZN.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.

Import QoW Qwf Qa0F QBr QxH QcV QbS QpD QxA QdLC QdLB.

Import IRBackCapDecoderItems(YkRZ).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZM.
Section Early.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition YlHe:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=> ~YBV p/\ (forall k,k<=25 ->kx k)
|_=>False end.
Theorem YlHf:spec_ok(strlit "rlp_item_header")YlHe.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _(header_table_ok F)header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Bad&Hx).
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;repeat first[contradiction|exact I|progress intros|progress values|shifts|unknown|open_step|progress unfold fails|match goal with|- _/\ _=>split end];unfold after in*;try solve[apply Hx;lia|contradiction].
all:try(intros;apply Hx;lia).
all:tests;numbers;try solve[contradiction|apply Hx;lia|lia].
Qed.
End Early.
Import QaK Qa0R Qa0Q Qa0H.
Lemma no_byte {F}(s t:state 64 F)pos finish k r:
mapped s ->Ya s(strlit "pos")pos ->Ya s(strlit "end")finish ->
pos<>finish -> ~YBV pos ->
evaluate(snd Yul,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(snd Yul)s=Some k ->k<=43.
Proof.
intros M P E Ne Bad Run OK W.
set(l:=[(strlit "pos",ValWord pos);(strlit "end",ValWord finish)]).
assert(I:env_is s l).
{ intros x v u;unfold l;cbn[assoc];unfold Ya in P,E.
destruct(YeO x(strlit "pos"))as[->|D];[congruence|].
destruct(YeO x(strlit "end"))as[->|D'];congruence. }
set(T:=[(strlit "rlp_item_header",YlHe)]).
assert(Valid:@specs_ok F T)by(apply specs_cons;[exact(YlHf F)|apply specs_nil]).
set(B:=fun j:N=>j<=43).
assert(G:forall w,goes T 10(snd Yul)l w 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)).
{ intro w;unfold T,l,B;rewrite Ya8x,Ya8u;unfold local_word.
open_step.
walk.
all:unfold YlHe,after in*;tests;try assumption;try lia.
- contradiction.
- split;[exact Bad|intros;lia]. }
pose proof(@goes_sound F T 10 Valid _ s l _ 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)M I(YLY F _) (G _)r t k Run OK W)as Cost.
destruct r as[[]|];cbn[outcome]in Cost;try contradiction;try exact Cost;first[destruct Cost as(? &_&Z);exact Z|destruct Cost as(? & ? &_&_&Z);exact Z].
Qed.
End QdZN.

Module QdZO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qwf Qa0N Qa0K Qa0J Qa0M QU Qxq Qa0G Qa0F Qa0.
Import panSem panProps.
Import QlH QZ QU QT QN.

Import QaK QaZ QaD Qxq QQ Qa0O Qa0N Qwf Qa0F QcD Qag QnN QfG Qzn Qa0U QbW Qat QaE Qc7 QbS Qc2 Qa0K Qa0J.

Import QoV Qa0H Qa0P Qa0Q Qa0R Qe5 QpD Qc9.
Import list.
Import QhI QmH QxA QdLB.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition walk_rank base limit pos(ends:list(word 64)):=47+624*Ypl(w2n base) (YrB base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:=
(Ya s(strlit "go") (n2w 0) /\n=0) \/
exists pos finish top floor ends,YBj s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YBV pos ->YrB base pos<x ->x<=limit ->
1+Ypl(w2n base)x limit<=Ypl(w2n base) (YrB base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkRP base(pos-base)%w B)as S0;fold(YrB base pos)in S0.
pose proof(YkRN(w2n base) (YrB base pos) (YrB base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YkRO(w2n base)x limit(YrB base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:
YBj s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->
evaluate(Ya75,s)=(None,t) ->
exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya77 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold YBj;subst t.
assert(Hfloor:Ya78 s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.

Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:
YBj s base limit pos finish top floor ends ->pos=finish ->
evaluate(Ya7C,s)=(None,t) ->
exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3q _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends);
[unfold YBj;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:
mapped s ->YBj s base limit pos finish top floor ends ->
FLOOKUP(locals s) (strlit "h")=Some(Ya8F h b flag) ->
Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->
YPj(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->
evaluate(Ya8c,s)=(None,t) ->
exists pos' finish' top' floor' ends',
YBj t base limit pos' finish' top' floor' ends' /\
YrB base pos<YrB base pos' /\ YrB base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5a _ _ _ _ _ _ _ stack)as U.
destruct(Ya5c _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5Z _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8c)in E;cbn[Ya8c evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))
then evaluate(Ya8Z,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YN4 _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YPj in fit;split;[lia|split;lia]].
unfold YBj,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Ya8Z,s)=(None,t))in E.
destruct(Ya8b s t base limit pos finish top floor ends _ _ M ltac:(unfold YBj;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YPj in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->
evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YBV p.
Proof.
intros M L ->E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
destruct(YaN YI(Yh guestFn_rlp_item_header) (set_locals(FEMPTY|++ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YBV p)M(YLY F _)eq_refl eq_refl
(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w&_&B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends:
mapped s ->YBj s base limit pos finish top floor ends ->
evaluate(Ya8r,s)=(None,t) ->
exists n,n+577<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8u in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8Q _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
assert(Read:YBV pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(Ya8q _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yy in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YQ;[exact B|exact M]).
set(s1:=set_var(strlit "h") (Ya8F h len flag) (set_locals(locals s)z))in*.
destruct(YdU _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8s local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdU _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:YBj s3 base limit pos finish top floor ends).
{ unfold YBj,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)
as(pos' &end' &top' &floor' &ends' &post&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7F;[repeat split;discriminate|]);exact post.
Qed.
Import Qa4 QcV QoW.
Theorem YlHg {F} charge g body(inv:state 64 F ->N ->Prop)
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall k,source_work charge body(dec_clock s)=Some k ->
match r with
|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m
|_=>k+charge(While g body)<=n end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as next.
destruct(YaN charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.


Import QdZN.
Lemma YlHh {F} (s t:state 64 F)pos base limit top floor ends k r:
mapped s ->YBj s base limit pos pos top floor ends ->
evaluate(snd Yul,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(snd Yul)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8x,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8x,Ybb in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7C,s)=(r,t))in Run.
change(YjB 4(work_layer YI(source_work YI)Ya7C s)=Some k)in W.
rewrite<-Ybb in W.
destruct(YaN YI Ya7C s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,YdJ((fun _=>None))Ya7C=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(Ye6(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.

Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k:
@Ycm F YI(snd Yul)573 ->
mapped s ->walk_invariant base limit s n ->evaluate(While(fst Yul) (snd Yul),s)=(r,t) ->
r<>Some TimeOut ->source_work YI(While(fst Yul) (snd Yul))s=Some k ->
k<=4+n.
Proof.
intros paid M inv run good W.
eapply(YlHg YI(fst Yul) (snd Yul) (fun st j=>mapped st/\ walk_invariant base limit st j));
[|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YI(While(fst Yul) (snd Yul)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya90 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(YlHh(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YBV pos))as[In|Bad].
+assert(L:YrB base pos<YrB base finish).
{ assert(N:YrB base pos<>YrB base finish).
{ unfold YrB;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5a _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8w(snd Yul)eq_refl _ _ B).
+pose proof(YQ _ _ _ _ B Map)as Mu.
assert(Rd:YBj(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8x,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(YlHh _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+624*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Ycm F YI(snd Yul)573 ->
mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->
YbL s(Yh guestFn__rlp_validate_items_body) (walk_cost 573(Ypl(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9R in E,W.
unfold walk_cost;set(size:=Ypl(w2n p0)0(w2n len0)).
replace(17+(47+624*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+
((1+operand_steps(Op Add[local_word "p";local_word "len"]))+
((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+624*size))))))by(change(2+(2+(4+(2+(7+(47+624*size)))))=17+(47+624*size));lia).
eapply YqP;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(YqP _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(YqP _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YAX _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(YqP _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YrB base(base+len)%w).
assert(off:YrB base base=0)by(unfold YrB;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YBj,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite Ybb in Work;cbn[work_layer]in Work.
set(loop:=While(fst Yul) (snd Yul))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaN YI loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+624*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,YrB;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite Ybb in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;
change(1+q<=7+(47+624*size)) ||change(1+(q+2)<=7+(47+624*size));nia.
Qed.
End QdZO.

Module QdZP.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.

Import QoW Qwf Qa0F QBr QxH QcV QbS QpD QxA QdLC QdLB.

Import IRBackCapDecoderItems(YkRZ).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZM QdZO.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation YbL:=(@Qc9.YbL F).
Definition validate_steps size:N:=144+624*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
YbL s(Yh guestFn_rlp_validate_items) (validate_steps(Ypl(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ypl(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- YbL _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>
assert(W:YbL s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YI(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YI c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(Ye6(YaX YaKm)YaKn(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGU p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(Ye6(YaX YaKm)YaKn(YaKl(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(Ye6(YaX YaKm)YaKn _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YI in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ypl(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply YkPI.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=624.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ypl(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
 
Definition total_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ypl(w2n p)0(w2n len) ->kx k) /\
forall t w' k,YBV p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ypl(w2n p)0(w2n t) ->kr(ValWord t)w' k
|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YPj _ ?h ?b,In:YBV _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlHd p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YPj _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YBV _,Fit:YPj _ ?h ?b|- _=>pose proof(YkRP p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YkRO(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
 
Definition count_base:N:=560.
Definition count_rate:N:=644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ypl(w2n p)0(w2n len)) ->kx k) /\
forall n w' k,w2n n<=Ypl(w2n p)0(w2n len) ->k<=count_steps(Ypl(w2n p)0(w2n len)) ->kr(ValWord n)w' k
|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,
l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n o<=w2n len/\w2n c<=Ypl(w2n p)0(w2n o) /\a<=20+count_rate*Ypl(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YBV(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ypl(w2n p)0(w2n o) ->
w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\
Ypl(w2n p)0(w2n o)+1<=Ypl(w2n p)0(w2n o+w2n t) /\
Ypl(w2n p)0(w2n o)+Ypl(w2n(p+o)%w)0(w2n t)<=Ypl(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ymu len);pose proof(Ymu p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkRP p o B);pose proof(YkRZ p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkRN(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YkRO(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YkPJ c(n2w 1))as S1;rewrite Y3a in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
count_spec[ValWord p;ValWord len]w kx kr ->
goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Yfk(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(YkRO(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YBV _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(YkRO(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkRZ p o(w2n(len-o)%w))as R;pose proof(Ymu p);pose proof(Ymu len);rewrite sub_value in*by lia;
specialize(R ltac:(unfold wrap in*;lia));pose proof(YkRN(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;
replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QdZP.

Module QdZQ.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Q3N Qw9 Qqt QHD QkJ Qzh QoW Qwf QcV QbS QxA QdLB QdZM QdZP.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCJ:match YaX(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygo room_cost).
Proof.
apply(Yy1 F _ _ _ _ _ alloc_lookup);pose proof YiCJ as Q;destruct(YaX(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y8S 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygo room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yi7.
Lemma count_all(p len:word 64)k:k<=count_steps(Ypl(w2n p)0(w2n len)) ->k<=count_steps Yi7.
Proof. pose proof(YkRM(w2n p) (w2n len) (Ymu p) (N.lt_le_incl _ _(Ymu len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ytw F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Ycm F YI(Yh guestFn_rlp_list_count) (count_steps Yi7).
Proof.
refine(Ytw F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yi7 in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Yfk(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;
repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Yds F(YaX decode_table).
Proof.
apply set_price;[exact(Y8S 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match YdJ(YaX decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Ycm F YI(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(YdJ _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye6 _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yi7,item_cost,decode_cost).
End QdZQ.

Module QdZR.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QoW Qwf QcV QbS QxA QdLB QdZM QdZP.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Definition slot_cost:N:=440.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCJ:match YaX(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygo room_cost).
Proof.
apply(Yy1 F _ _ _ _ _ alloc_lookup);pose proof YiCJ as Q;destruct(YaX(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y8S 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygo room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yi7.
Lemma count_all(p len:word 64)k:k<=count_steps(Ypl(w2n p)0(w2n len)) ->k<=count_steps Yi7.
Proof. pose proof(YkRM(w2n p) (w2n len) (Ymu p) (N.lt_le_incl _ _(Ymu len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ytw F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yi7+540*Yi7.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,
l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n i<=w2n count/\a<=500+count_steps Yi7+540*w2n i.
Theorem slices_price:@Ycm F YI(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Ytw F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ypl _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>
assert(Bn:w2n n<=Yi7)by(eapply N.le_trans;[exact Sz|apply YkRM;[apply Ymu|apply N.lt_le_incl,Ymu]]);apply(Yfk(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YkRW;pose proof(Ymu n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QdZR.

Module QdZS.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcV Qa5W Qa5Y QBB Qa3I Qa5Z Qa5X QbS Qa0Y Qc9 Qav QT QN QQ Qat QfU Qa1Y Qa0X QbW Qom QJ QdLE.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qqt QdZM QdZP QdLB QxA.

Definition quick_read:=QdLE.capped_prices
|+ (strlit "rlp_item",QdZR.item_cost)
|+ (strlit "rlp_list_count",count_steps Yi7)
|+ (strlit "rlp_list_to_slices",QdZR.slices_cost)
|+ (strlit "rlp_decode_fully",QdZQ.decode_cost).
Definition capped_prices:=List.fold_left YkRa YkRb quick_read.
Lemma capped_prices_sound F:@Yds F(YaX capped_prices).
Proof.
unfold capped_prices;apply YkRe;unfold quick_read.
refine(YmM _ _ _ _ _ _ _ _(QdZQ.decode_price F)).
refine(YmM _ _ _ _ _ _ _ _(QdZR.slices_price F)).
refine(YmM _ _ _ _ _ _ _ _(QdZQ.count_price F)).
refine(YmM _ _ _ _ _ _(QdLE.capped_prices_sound F)_(QdZR.item_price F)).
all:vm_compute;reflexivity.
Qed.
 
Definition decoder_row:N:=Eval vm_compute in match YdJ(YaX capped_prices) (snd Ylq)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:YdJ(YaX capped_prices) (snd Ylq)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaX decoder_from_row YasU decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3m F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y9Y F(strlit "_decode_witness_node") (YasU(decoder_from_row decoder_row))).
{ apply(YasX _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasV F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yaf7 _ _ _(capped_prices_sound F) (YafF _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QdZS.

Module QdZT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa1D QdUF.
Definition residual(hp:word 64):N:=(2952790016-w2n hp)/8.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbI next fp sp ->
w2n hp+8*(Ya9x f+2)<=w2n next ->
Yon(residual next) (f::fs)2<Yon(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold Yon,residual;cbn[chain_work];lia.
Qed.
Theorem YlHi {F} (s t:state 64 F)hp fp sp root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s Ygv(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd Ylq,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbI hp' fp sp' /\ Ya t YbJ root' /\
Ya t Ygv(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
(mode=2 \/mode=0) /\
Yon(residual hp')fs' mode<Yon(residual hp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(paid_step_call _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->
YaL z next fp sp ->YbI next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcQ s(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;reflexivity.
- unfold Yon,residual;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&Fund&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;reflexivity|exact(funded_frame _ _ _ _ _ _ Ot Fund)]]]]].
Qed.
End QdZT.

Module QdZU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.

Import QdLE QdZS QdZT Qc7.
Definition slow {F}(s:state 64 F):N:=
match FLOOKUP(locals s)Ygv with Some(Val(panSem.Word w)) =>
if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma YlHj {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)Ygv)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Ylq with If _ _ b=>b|_=>panLang.Skip end.
Definition YlHk:N:=21287455584669.
Lemma YlHl:YdJ(YaX capped_prices)other=Some YlHk.
Proof. vm_cast_no_check(eq_refl(Some YlHk)). Qed.
Print YlHk.
Lemma YlHm {F}(s t:state 64 F)j w:
Ya s Ygv w ->w<>n2w 1 ->mapped s ->
evaluate(snd Ylq,s)=(None,t) ->
source_work YI(snd Ylq)s=Some j ->j<=22000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local Ygv)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Ylq,s)=evaluate(other,s))by(apply YnV;exact G).
rewrite A in E.
destruct(YaN YI other s)as[k K].
assert(B:@Ycm F YI other YlHk)by exact(Ye6 _(capped_prices_sound F)_ _ YlHl).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YI(If(Cmp Equal(Var Local Ygv)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite Ybb in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ybb in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+YlHk);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End QdZU.

Module QdZV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk QdZU.

Lemma YlHn {F}(s t:state 64 F)hp fp sp root fs mode j:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->
source_work YI(snd Ylq)s=Some j ->j<=105000000000000 ->
j+slow t<=63500000000000+slow s.
Proof.
intros(M&Ptr&O&Top&Md&Ch&Own&_)E W L.
destruct(bool_decide(n2w mode= (n2w 1:word 64)))eqn:A.
- apply(proj1(bool_decide_spec _))in A;rewrite A in Md.
destruct(QdZT.YlHi s t hp fp sp root fs M Ptr O Top Md Ch Own E)
as(a&b&c&d&m&_&_&_&_&Next&_&_& [->| ->] &_);
unfold slow;unfold Ya in Md,Next;rewrite Md,Next;
change(j+0<=63500000000000+41500000000000);lia.
- assert(D:n2w mode<>(n2w 1:word 64))by(intro H;pose proof(proj2(bool_decide_spec _)H);congruence).
pose proof(YlHm s t j _ Md D M E W);pose proof(YlHj t);lia.
Qed.
Lemma scan_floor:floor_ok(snd Ylq)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Ycm F YI(snd Ylq)price.
Hypothesis Fits:price<=105000000000000/\ 8000000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(8*n+8).
Definition funded_inv(s:state 64 F)n:=has_heap s/\ exists d,funded s d/\ n=bank d+slow s.
Lemma bank_room s n:funded_inv s n ->C*room s<=n.
Proof.
intros((lo&hp&H&B) &d&E& ->).
apply N.le_trans with(bank d);[|lia];unfold bank.
rewrite(YDg s hp H(proj2 B));apply N.mul_le_mono_l.
change(w2n Yz)with 2952790016.
destruct E as[((p&fp&sp& (P&_) & ->) &_)|(p&fp&sp&root&fs&mode& (_& (P&_) &_) & ->)];
rewrite P in H;injection H as<-;unfold Yon,residual;lia.
Qed.
Lemma funded_cost s n r t k:funded_inv s n ->evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->
k+owed C r t<=YI witness_scan+price+n.
Proof.
intros Start E Nt W.
refine(Yl6E C _ _ funded_inv price bank_room _ n s r t Start E Nt _ W).
intros z m v res u I Guard NZ Clock Body Good j J.
pose proof(bank_room z m I)as Bound.
destruct I as(H&d&I& ->).
destruct I as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
- change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
- pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
pose proof(YhK _(dec_clock z)_ _ scan_floor(proj1 Config)H Body)as Room.
change(resumes res=true ->room u<=room z/\ has_heap u)in Room.
assert(Exit:j+owed C res u<=bank(Yon(residual hp)frames mode)+slow z+price).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
pose proof(YlHn(dec_clock z)u hp fp sp root frames mode j Config Body J ltac:(lia))as Bill.
change(slow(dec_clock z))with(slow z)in Bill.
exists(bank d+slow u);fold witness_scan;split;[unfold bank;nia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*assert(S:YI witness_scan<=100)by(vm_compute;discriminate);unfold bank;nia.
Qed.
End Funding.
End QdZV.

Module QdZW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdZV QdZU Qc7.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yfx C(set_var key v s)q n) ->
Yfx C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?Ybb in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaN YI q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
destruct(Q v eq_refl o z j B Nt J)as(P&G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.

Lemma scan_return(s:state 64 F)p e a:
Yfx C s p a ->Yfx C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ybb in W;
destruct(YaN YI p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as<- <-;split;
try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in*;change(room(empty_locals u))with(room u)in*;change(YI(Seq p(panLang.Return e)))with 1 in*;match goal with|- _+ ?x<= ?y=>change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.

Import QB5 QdLE QdZS.
Definition witness_rate:N:=8000000000000.
Definition body_allowance C:=YI witness_scan+decoder_row+24*C+41500000000000.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:
witness_rate<=C ->mapped s ->has_heap s ->YaL s hp fp sp ->YbI hp fp sp ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=105000000000000/\ 8000000000000<=C) /\ 0<C).
{ unfold witness_rate in Big;split;[split;[vm_compute;discriminate|assumption]|lia]. }
assert(Goal:forall b,Yfx C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->
Yfx C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];
eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;
eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with|- Yfx _ ?st _ _=>set(entry:=st)end.
assert(Rank:funded entry(Yon(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(Yon(residual hp) []1)+slow entry))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YDg s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yz)with 2952790016.
pose proof(YlHj entry);unfold bank,Yon,residual,body_allowance in*;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(YhK witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YI ?p] =>let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End QdZW.

Module QdZX.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import Qde Qau Qcn.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa Qcz Qav Qfp QdZW QeM QeO Qfm.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>
bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
Yb7 C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u Site Mu H;set(start:=set_clock k s0)in*.

assert(A:Y8 u).
{ refine(YkR scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp&Ptr&O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdZX.

Module QdZY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUH QdUG QdUI Qfp Qgk.
Import panProps.
Import QdUJ Qc7 Qld QdLE QdZW.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaX capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdZX QeM QeO QJ QG.
Definition from_base:N:=343849698409456.
Definition decode_base:N:=343849698409350.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",337679252378161);(strlit "_decode_witness_node_mpt",337679252378128);
(core_name,337679252378107)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq funded_prices)).
Proof.
refine(YbZ _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ykgl witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Yfi;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YHV.
+intros f ps p sh m L Q;discriminate Q.
+intros ps p sh L;rewrite core_lookup in L;injection L as _<- _;exact B.
Qed.
End QdZY.

Module QdZZ.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 QdZY QdZW.
Definition ws_prices:=paid_table(over Yl6i)funded_prices Yl6k.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq ws_layers)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yl6j funded_environment)).
intros input ctxt s0 k(E&R).
exact(Ykgl witness_rate _ _ _ Yl6k E _ _ R ws_checked).
Qed.
Import Qfp Qrp Qq1 QuZ QkL QaX QbS Qc2.
Definition hot_calls:=List.map strlit["trap_with";"check_gas";"is_warm_storage_key";"warm_storage_key";"jset";"get_pre_state_account_optional";"get_account_optional";"set_storage";"get_storage";"get_storage_original";"op_sload";"op_sstore"].
Import QdNc QdLD.
Definition hot_seed:=(strlit "alloc",84)::ws_layers.
Definition hot_prices:=paid_table(over Yl6i)hot_seed hot_calls.
Definition hot_layers:=Eval vm_compute in match hot_prices with Some l=>l|None=>[]end.
Lemma hot_checked:hot_prices=Some hot_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem hot_environment:covered_starts(fun _ _ s0 k=>
Yeh witness_rate QG.entry_call(set_clock k s0) (Ycq hot_layers)).
Proof.
refine(YbZ _ _ _(YaA _ _ Yl6j ws_environment)).
intros input ctxt s0 k(E&R).
refine(Ykgl witness_rate _ _ _ hot_calls E _ _ _ hot_checked).
apply YHV;[exact R|].
intros ps p sh L;rewrite QdLD.alloc_lookup in L;injection L as _<- _;apply QdNc.alloc_paid.
Qed.


Definition sstore:=Eval vm_compute in match Ycq hot_layers(strlit "op_sstore")with Some p=>p|None=>0 end.
Definition sload:=Eval vm_compute in match Ycq hot_layers(strlit "op_sload")with Some p=>p|None=>0 end.
Print sstore. Print sload.
Lemma hot_prices_checked:
Ycq hot_layers(strlit "op_sstore")=Some sstore/\
Ycq hot_layers(strlit "op_sload")=Some sload.
Proof. vm_compute;split;reflexivity. Qed.
Import Qpb.
Definition hot_rows:list Ydu:= [(strlit "op_sstore",([],sstore));(strlit "op_sload",([],sload))].
End QdZZ.

Module QdZa.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m/\w=w0/\
l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->Yjc w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQB eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ymu;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(Yfk(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQG by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply Yvp in H1;cbn[word_cmp]in H1;exact(YkQJ _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YAu in H1;exact(YkQK _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAu in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End QdZa.

Module QdZb.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdWX.





Lemma YlHo w p i c:Yjc(stored w(cell p i)c)p i=c.
Proof. unfold cell,Yjc,YgO,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YlHp p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n/\w2n n<=w2n m/\w2n m<=512) /\Yjc w v(w2n n-1)=t/\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
 
Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=n-1/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\wg w=g/\Yjc w v(n-1)=t/\(i<n-1 ->large(Yjc w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=m/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\large(Yjc w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in*;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in*;lia|reduce;split;intro G].
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- QdVd.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(YlCy F t Tp Tl)QdVd.big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdVd.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdVd.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdVd.next_word _ _ S2)as(u&v3& -> &S3);
destruct(QdVd.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdVd.next_word _ _ S4)as(v&v5& -> &S5);destruct(QdVd.next_word _ _ S5)as(n&v6& -> &S6);
destruct(QdVd.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdVd.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(QdVd.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
- lwalk;fin Hx.
{ change([ValWord(Yjc w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w/\exists s,_|- _=>destruct Y as(->&s&Eq&Lf);injection Eq as ->end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i&Le& -> &Pay&Gu&Tu&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z|- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YkQH in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[exact Gu|split]]]].
- match goal with|- Yjc(stored _ _ ?c)_ _=t=>change(Yjc(stored u1(cell vn i)c)v(n-1)=t)end;rewrite Ykuu by(apply ApartV;lia);exact Tu.
- intros _;match goal with|- large(Yjc(stored _ _ ?c)_ _)=>change(large(Yjc(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+rewrite YlHo;change(YgO u1(v+n2w(n-1)*n2w 8)%w)with(Yjc u1 v(n-1));rewrite Tu;exact(YlCw t _ s Tl Lf).
+rewrite Ykuu by(apply YlHp;lia);apply Big;lia. }
apply Ykw0 in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Yjc(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply YlCx;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite Ykuu by(apply ApartU;lia). rewrite Ykuu by(apply YlHp;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i&Le& -> &Pay&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Yjc(stored _ _ ?c)_ _)=>change(large(Yjc(stored u2(cell un i)c)vn(n-1)))end.
rewrite Ykuu by(apply ApartU;lia);exact Big. }
apply Ykw0 in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with|-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with|- large(YgO(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply YlCx;rewrite EX at 1;change(large(Yjc(stored u2(cell un 0)c)vn(n-1)))end.
rewrite Ykuu by(apply ApartU;lia);exact Big. }
rewrite((QdVd.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(QdVd.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in*;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in*;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(YlCz l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh&rh&g&tc&Tc&Low& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try match goal with
|L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- YlCz _ _ _ _ _=>
destruct(YlD0 r vtop tc Bv Tc Low L)as(T1&T2);
do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in*;lia]]]
| |- YlCz _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in*;lia]]]end.
 
all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite((QdVd.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfk(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
Qed.
End QdZb.

Module QdZc.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Definition short(vs:list(panSem.v 64)) (_:world):Prop:=YkPf vs<=4096.
Definition YlHq:=tracked short 51000(fun _ _ _ _=>True).
Lemma YlHr F f b r P:r<=96 ->b<=38 ->
@spec_ok F f(guarded fits(fun vs=>scan_steps b r(YkPf vs))P) ->
@spec_ok F f YlHq.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A&X&Y).
unfold short in A.
assert(C:scan_steps b r(YkPf vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(YkPf vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(YkPf vs/8+YkPf vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YlHq);(strlit "memzero",YlHq);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YlHs F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YlHr F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPj F)).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
Qed.
End QdZc.

Module QdZd.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Definition YlHt(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n/\ w2n n<=512/\ w2n m<=512) /\Yjc w v(w2n n-1)=t/\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem YlHu F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlHt vs w t)fast_price(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YlHs F t Tp Tl)QdMG.Ykcm eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).

(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdVd.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdVd.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdVd.next_word _ _ S2)as(v&v3& -> &S3);
destruct(QdVd.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdVd.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdVd.next_word _ _ S5)as(q&v6& -> &S6);
destruct(QdVd.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdVd.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).

unfold guestFn_bn_mod,fast_table,YlHq;cbn[Yh body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply Yvp in H1;cbn[word_cmp]in H1;rewrite YqR in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply Yvp in H1;cbn[word_cmp]in H1;rewrite YqR in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply YAu in H1;cbn[word_cmp]in H1;rewrite YqR in H1;apply N.ltb_ge in H1.
destruct H0 as(-> &j&E&Le&_);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QdZd.

Module QdZe.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.


Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with
[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>
QbFY.YkG a H q(8*w2n m) /\ QbFY.YkG a H r(8*w2n n) /\
QbFY.YkG a H un(8*w2n m+8) /\ QbFY.YkG a H vn(8*w2n n)
|_=>False end.
Theorem YlHv F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->
@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few&Space)&Hx&Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx
(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QdVd.big_decl as B;unfold YlI in B;rewrite B in D;injection D as<- <- <-.

(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdVd.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdVd.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdVd.next_word _ _ S2)as(src&v3& -> &S3);
destruct(QdVd.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdVd.next_word _ _ S4)as(divisor&v5& -> &S5);destruct(QdVd.next_word _ _ S5)as(n&v6& -> &S6);
destruct(QdVd.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdVd.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.

destruct Few as((N1&NM&Mx)&_);destruct Space as(Q&R&U&V).
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbGA.YfeJ s u a _ H(proj1 M)Hd _ E).
refine(QbGB.YfeK a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as<-;assumption.
Qed.
End QdZe.

Module QdZf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.



Definition YlHw a H:=tracked(fun vs w=>short vs w/\ match vs with panSem.Val(Word p)::_=>QbFY.YkG a H p(YkPf vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YlHx F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YlHw a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlHr F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkPj F)ps p sh D s w vs kx
(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbu.Yaws _ _ _ _ D)as Ch.
pose proof QdMG.copy_decl as B;unfold YlI in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbFY.YkG a H dst(w2n len))in Space;unfold QbFY.YkG in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbu.YgR _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q5G.YdOC s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YlHy F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YlHw a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlHr F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkPl F)ps p sh D s w vs kx
(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbu.Yaws _ _ _ _ D)as Ch.
pose proof QdMG.Ykcn as B;unfold YlI in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbFY.YkG a H dst(w2n len))in Space;unfold QbFY.YkG in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbu.YgR _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Qacn.YdBs s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End QdZf.

Module QdZg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf.
Definition YlHz t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YlHw a H);(strlit "memzero",YlHw a H);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YlI0 F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->@specs_ok F(YlHz t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YlHx F a H Hd)|apply specs_cons;[exact(YlHy F a H Hd)|apply specs_cons;[exact(YlHv F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YlI1 a H(vs:list(panSem.v 64)):=match vs with
[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YlI2 F t a cap:0<w2n t ->w2n t<2^32 ->cap<dimword 64 ->@spec_ok F(strlit "bn_mod")
(tracked(fun vs w=>YlHt vs w t/\ YlI1 a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YlHz t a cap)40 _ _ _ _ _(YlI0 F t a cap Tp Tl Hd)QdMG.Ykcm eq_refl).
intros vs w kx kr Sh((Few&Space)&Hx&Hr).


(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdVd.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdVd.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdVd.next_word _ _ S2)as(v&v3& -> &S3);
destruct(QdVd.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdVd.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdVd.next_word _ _ S5)as(q&v6& -> &S6);
destruct(QdVd.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdVd.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).


destruct Space as(Q&R&U&V).
unfold guestFn_bn_mod,YlHz,YlHw;cbn[Yh body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> &j&E&Le&_);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply Yvp in H1;cbn[word_cmp]in H1;rewrite YqR in H1;apply N.ltb_lt in H1;
rewrite small_word in H1 by(unfold wrap;lia);
assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);
assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by
(rewrite<-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in*;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QbFY.YkG a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QbFY.YkG in*;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QbFY.YkG a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QbFY.YkG in*;rewrite sum_value;unfold wrap in*;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply YAu in H1;cbn[word_cmp]in H1;rewrite YqR in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QbFY.YkG in*;intuition lia.
Qed.
End QdZg.

Module QdZh.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Local Transparent Yi guestAst.
Lemma YlI3:YlI(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yh guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256/\w2n nb<=256/\
(forall i,i<w2n na+w2n nb ->cell dst i<>x)
|_=>False end.
Definition YlI4 x w E n step cap(l:env) (u:world)k:Prop:=
up_state E(strlit "i")n step cap l u k/\wm u x=wm w x.
Definition YlI5 x w E n step cap(l:env) (u:world)k:Prop:=
up_with E(strlit "j") (strlit "carry")n step cap l u k/\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma YlI6 x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YlI7:N:=5300000.
Theorem YlI8 F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YlI7(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlI3 eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A&B&Away).
rewrite<-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in*;set(n:=w2n nb)in*;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yh body];unfold YlI7 in*.
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(YlI4 x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i&Le& -> &Pay) &Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
+rewrite YlI6;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(YlI4 x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i&Le& -> &Pay)&Same);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(YlI5 x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j&cr&Lj& -> &P)&S);rename G into Less;iterate X.
*apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlI6;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
*lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlI6;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
+lwalk;spend X;apply R;[unfold after in*;lia|exact Same].
Qed.
End QdZh.

Module QdZi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.

Definition YlI9:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YlI7(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YlIA cap:spec:=fun vs w kx kr=>exists t a,0<w2n t/\ w2n t<2^32/\
tracked(fun vs w=>YlHt vs w t/\ YlI1 a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YlIB H:specs:=[(strlit "bn_mul",YlI9);(strlit "bn_mod",YlIA H)].
Lemma YlIC F H:H<dimword 64 ->@specs_ok F(YlIB H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlI8 F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YlI2 F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with
|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b)
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yh guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YlID i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YlIE bound(l:env) (w:world)k:Prop:=exists i,i<=8192/\l=YlID i/\YgO w x=t/\k+186000000*i<=bound.
Lemma YlIF w j k d tail(kx:N->Prop)kb kn kr:
0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->
YlHt args w t ->YlI1 x cap args ->j<=8192 ->
(forall a,a<=k+186000000*j+100 ->kx a) ->
(forall u a,YgO u x=t ->a<=k+186000000*j+100 ->kn(YlID 0)u a) ->
goes(List.app(YlIB cap)tail) (Datatypes.S d)bit_loop(YlID j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes&Top&A&B).
change(YgO w x=t)in Top.
unfold bit_loop;cbn[Yh guestFn_modexp body loops_of List.app List.hd YlIB].
apply(Yfk(YlIE(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i&Li& -> &U&Pay).
unfold YlID;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QdNk.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with
| |- YlI9 _ _ _ _=>exists x
| |- YlIA _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]
end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,YlI7 in*;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold YgO;repeat match goal with H:wm ?a x=wm ?b x|- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with|- Yjc ?u _ _=_=>change(YgO u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,YlI7 in*;lia]]].
- rewrite QdNk.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End QdZi.

Module QdZj.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qae QxB.
Local Transparent Yi guestAst.
Lemma reserve_decl:YlI(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YlIG(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,
v=ValWord p/\heap_at w p/\heap_at u q/\w2n p+w2n n<=w2n q/\wm u=wm w
|_=>False end.
Definition YlIH:=tracked(fun _ w=>exists p,heap_at w p)100 YlIG.
Lemma YlII F:@spec_ok F(strlit "alloc")YlIH.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr&Ptr&Bound)&Hx&Hr)r t k E Nt K.
pose proof(Y0w F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold YlI in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdT s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|apply Hr;[exact Le|]].
exists p,(Yab p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yi guestAst.
Lemma mark_decl:YlI(strlit "heap_mark") [] (Yh guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIJ:YlI(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mark_result:=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Yl2q F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_&X&R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yh body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with
[panSem.Val(Word a);panSem.Val(Word b)]=>u=w/\exists z,v=ValWord z/\w2n z=N.max(w2n a)(w2n b)
|_=>False end.
Definition YlIK:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YlIK.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YlIJ eq_refl).
intros vs w kx kr Sh(_&X&R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yh body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvp in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_lt in H;lia
|H:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;lia end.
Qed.
End QdZj.

Module QdZk.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qwf QxA.


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.

Open Scope N_scope.
Import QcV Qa5U QdM5 Qpw.
Local Opaque evaluate source_work.

 
Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YKN,[]).

Import Qbg QPz.
Local Transparent Yi guestAst.
Lemma Yc0G:arithmetic_read_only(arithmetic_reader 2) (Yh guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIL:YlI(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yh guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlIM:rng:=(18446744073709551615,8191).
Lemma YlIN:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,YlIM)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,YlIM).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarT F)|constructor]. }
destruct G as(_&Rows);rewrite YlIN in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged YlIM v/\u=w).
Lemma YlIO F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le&Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof YlIL as T;unfold YlI in T;rewrite T in D;injection D as<- <- <-.
pose proof(Ydk _(@YbQ F 2)_ Yc0G s u _(proj1 M)E)as P.
unfold Qag.Yy in P;injection P as U G;unfold YM1;rewrite U,G;exact W.
Qed.
End QdZk.

Module QdZl.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import QdZb QdZh.
Lemma shr2 a(z:word 64):
wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as<-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):
w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite<-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):
w2n a<2^32 ->
wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->
w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YkQH in S;[subst y|lia].
pose proof(QdLB.YkRQ b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite Ykvd by(unfold radix32;change(2^32)with 4294967296 in*;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4M;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4M;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition YlIP w d n:=forall j,j<n ->w2n(Yjc w d j)<2^32.
Lemma YlIQ w d n i y:i<n ->n<=256 ->YlIP w d n ->w2n y<2^32 ->
YlIP(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHo;exact Y|].
rewrite Ykuu by(apply YlHp;lia);apply S;exact J.
Qed.
End QdZl.

Module QdZm.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import QdZb QdZh.

Import QdZl.
Local Transparent Yi guestAst.
Lemma from_decl:YlI(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
YlIP u d m/\same_away d m w u/\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=
exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\
YlIP u d(if first then i else n) /\same_away d n w u/\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlI6 by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlIP w d i ->YlIP(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHo;reflexivity|].
rewrite Ykuu by(apply YlHp;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAu in G;cbn[word_cmp]in G;rewrite YqR,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlIQ;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdZm.

Module QdZn.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.
Local Transparent Yi guestAst.
Lemma YlIR:YlI(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yh guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YlIS F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlIR eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlHw a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlIK);
(strlit "alloc",YlIH);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YlHq);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygo 100)].
Definition mod_specs:=List.app(YlIB 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlIB List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlIC F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlI9 eq_refl). }
{ exact(YlIC F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlIA 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl2q.
- apply max_ok.
- apply YlII.
- apply from_spec.
- apply QdZa.count_spec.
- apply YlIO.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlHx F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply YlIS.
- apply YkS1.
- apply specs_nil.
Qed.
End QdZn.

Module QdZo.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdZn.

Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlIT p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=
0<w2n n/\ w2n n<=w2n nmd/\ w2n nmd<=256/\w2n nbd<=256/\
w2n big=N.max(w2n nbd) (2*w2n n) /\
w2n md+8*w2n nmd+8<=w2n bd/\ w2n bd+8*w2n big+8<=w2n base/\
w2n base+8*w2n n<=w2n r/\ w2n r+8*w2n n<=w2n prod/\
w2n prod+16*w2n n<=w2n q/\ w2n q+8*w2n big+8<=w2n un/\
w2n un+8*w2n big+16<=w2n vn/\ w2n vn+8*w2n n<=2952790016.

Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1&N2&N3&N4&N5&D1&D2&D3&D4&D5&D6&D7&D8).
Lemma YlIU:w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YlIV i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlIT;lia. Qed.
Lemma YlIW i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlIT;lia. Qed.
Lemma YlIX:QbFY.YkG(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof YlIU;layout;unfold QbFY.YkG;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YlIY p m dst w t:w2n m<=w2n big ->YgO w(cell md(w2n n-1))=t ->
YlHt(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply YlIT;lia.
- intros i I;intro E;symmetry in E;refine(YlIT un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YlIZ p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->
YlI1(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof YlIU;layout;intros;cbn[YlI1 reduce_args rooms];unfold QbFY.YkG;repeat split;try right;lia.
Qed.
End Layout.
End QdZo.

Module QdZp.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdZn.

Import QdZo QdZl.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.


Lemma YlIa b(v:word 64):w2n b<=1024 ->
wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->
w2n v=(w2n b+3)/4/\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YlIb(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YlIc(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma YlId(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YlIc,?small_word;unfold wrap;try lia;rewrite ?YlIc,?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlIe d n w m:YlIP w d m ->0<n ->n<=m ->Yjc w d(n-1)<>n2w 0 ->
0<w2n(Yjc w d(n-1)) /\w2n(Yjc w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(Yjc w d(n-1)))0)as[E|];[exfalso;apply C;rewrite<-E,n2w_w2n;reflexivity|lia].
Qed.
End QdZp.
