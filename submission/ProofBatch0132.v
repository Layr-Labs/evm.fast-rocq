From Candidate Require Import ProofBatch0063 ProofBatch0122 ProofBatch0089 ProofBatch0092 ProofBatch0082 ProofBatch0053 ProofBatch0090 ProofBatch0123 ProofBatch0008 ProofBatch0120 ProofBatch0065 ProofBatch0121 ProofBatch0044 ProofBatch0042 ProofBatch0091 ProofBatch0088 ProofBatch0081 ProofBatch0014 ProofBatch0009 ProofBatch0000 ProofBatch0116 ProofBatch0131 ProofBatch0119 ProofBatch0117 ProofBatch0015 ProofBatch0125 ProofBatch0075 ProofBatch0076 ProofBatch0062 ProofBatch0039 ProofBatch0070 ProofBatch0073 ProofBatch0069 ProofBatch0068 ProofBatch0056 ProofBatch0047 ProofBatch0035 ProofBatch0001 ProofBatch0013 ProofBatch0051 ProofBatch0054 ProofBatch0067 ProofBatch0043 ProofBatch0004 ProofBatch0005 ProofBatch0023 ProofBatch0046 ProofBatch0030 ProofBatch0059 ProofBatch0018 ProofBatch0055 ProofBatch0024 ProofBatch0037 ProofBatch0072 ProofBatch0060 ProofBatch0052 ProofBatch0026 ProofBatch0049 ProofBatch0022 ProofBatch0095 ProofBatch0045 ProofBatch0016 ProofBatch0124 ProofBatch0006 ProofBatch0012 ProofBatch0011 ProofBatch0078 ProofBatch0118 ProofBatch0040 ProofBatch0061 ProofBatch0036 ProofBatch0087 ProofBatch0038 ProofBatch0057 ProofBatch0084 ProofBatch0028 ProofBatch0033 ProofBatch0034 ProofBatch0050 ProofBatch0074 ProofBatch0077 ProofBatch0029 ProofBatch0102 ProofBatch0111 ProofBatch0106 ProofBatch0080 ProofBatch0093 ProofBatch0105 ProofBatch0112 ProofBatch0129 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0130 ProofBatch0094 ProofBatch0126 ProofBatch0103 ProofBatch0025 ProofBatch0019 ProofBatch0027 ProofBatch0058 ProofBatch0066 ProofBatch0020 ProofBatch0071 ProofBatch0115 ProofBatch0099 ProofBatch0097 ProofBatch0096 ProofBatch0127 ProofBatch0128 ProofBatch0086 ProofBatch0098 ProofBatch0083 ProofBatch0085 ProofBatch0041 ProofBatch0100 ProofBatch0064 ProofBatch0101 ProofBatch0110.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QdHP.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHO Qa1g QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdHP.

Module QdHQ.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHP Qa12 QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdHQ.

Module QdHR.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHQ QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdHR.

Module QdHS.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHR Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdHS.

Module QdHT.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHS QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QdHT.

Module QaP7.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHT QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.
Definition Yfn5(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y2E start pre m env first lower bs pl rows n bo arr ws cells ->
YcB pre bs /\(forall p,caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo env YfP p ->lower<=clock p ->
Yau p ->Yau env).

Lemma Yhx9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfn5 start lower ->Yhyc start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intro Fresh].
destruct(YbTr input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
exact(Pass p Head Tail Time Live).
Qed.
End QaP7.

Module QaP8.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QaP7 QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.

Import QJ Qc6S.
Definition YfnX(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y2E start pre m env first lower bs pl rows n bo arr ws cells ->
YcB pre bs /\(forall p,caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo env YfP p ->lower<=clock p ->
forall bound,child_run YfP p Yr5 bound ->
caller_path YeW Yeo env Yr5 bound ->
Yau bound ->Yau env).

Lemma Yhx7 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YfnX start lower ->Yfn5 start lower.
Proof.
intros D start U P Step pre m env first bs pl rows n bo arr ws cells Path.
destruct(Step pre m env first bs pl rows n bo arr ws cells Path)as(Link & Pass).
split;[exact Link|intros p Head Tail Time Live].
destruct(YfnY input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(Pass p Head Tail Time bound Edge Post Links).
Qed.
End QaP8.

Module QbD6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.
Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QbR.
Import Qabz QEz.
Import Q9p QsQ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QaV0 Qa9R QbnO Qawo.
Import QbnP QaAj QamM.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Import Qn0.
Import Qann QLu.
Import QakZ Qame.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import Qawd QbKR QcC.


Import QaQw Qcs QSd Qbj5 QbDQ QbnV QbgH.
Definition Ye6c(start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
reached QG.entry_call start Yaq out ->reached Yaq out YfP price ->
reached YfP price(Yp2 balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->Yhf tx storage s ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

Yau s ->Yau t.

Theorem Yhyu input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y2E start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfy "price")YfP p(YdF false)m ->
caller_path YeW Yeo e YfP p ->

child_run YfP p Yr5 bound ->
Yau bound ->

Ye6c start lower ->Yau e.
Proof.
intros D start U P(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3r start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(YYb start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YbTs input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(Ycwh input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(Yc2v p bound0 bound(YN _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(Yg2X input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydm Yar=true)FromPre));exact Journal. }
destruct(YUW start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch & actual & _ & _ & Names).
destruct(Names _ _(reached_root YfP p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key).
refine(proj2(Yhx5 input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)_(conj Lq(conj Cq Eq))Mq)).
intros balance u v r R Jv ArgName(LayEd & ScanEd & EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)
ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd).
Qed.
End QbD6.

Module QaFW.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QaP8 QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.

Import QJ Qbj5 QabJ.

Import QbD6.
Definition Yhx1(start:state 64 HostMemory.HostMemory)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y2E start pre m env first lower bs pl rows n bo arr ws cells ->
YcB pre bs.
Definition Yhyv start lower:=Yhx1 start lower /\Ye6c start lower.

Lemma Yhya input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yhyv start lower ->YfnX start lower.
Proof.
intros D start U P(Index & Edit)pre m env first bs pl rows n bo arr ws cells Path.
split;[exact(Index pre m env first bs pl rows n bo arr ws cells Path)|].
intros p Head Tail Time bound Edge Post Live.
exact(Yhyu input ctxt s0 k pre m env first lower bs pl rows n bo arr ws cells p bound D U P Path Head Tail Edge Live Edit).
Qed.
End QaFW.

Module QdHU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import QaQw Qav4 Q8d Qa8q QsQ Qbo.
Import QSd QaV1 QbeU.

Import QbAl QgD QaJZ QcC.
Theorem Yhyi input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yp2 balance)s ->
(forall en nib,reached Yaq out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n YF<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(Yp2 balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau s ->exists mid fin,reached(Yp2 balance)s Ywb mid /\
evaluate(Ywb,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ycs bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
Yau mid /\
Ya mid(strlit "addr")key /\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Yp2 balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YaS7 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yb8 s en eq_refl Links)Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Amount:YbkM b balance).
{ intros Bal x X;apply(Yb7F start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(YcAY _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yaa h(n2w 56))in *.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(YYc b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ refine(Y3V b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht
ltac:(lia)Dm Be _(Yb8 z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yo z hh)in Hh;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Old x Ex).
+ split.
* unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YaeA bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QdHU.

Module QdHV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import QCp QfS Qck QaD Qge QbX QcV Qbm Qcq Qbb QaT Qae Qad QZ Qbn Qb5 Qaq QY QaI.
Open Scope N_scope.
Import QF3 Qcb Qar Qbx Qa9 Qa4 QbM QbI.
Import Qem Qac2 QhA QeU QdU QSj Qc4 QgC QasK QQ.
Import Parameters.

Import QD2 QHU.
Import Ast.
Import QbnM Qie QDw QT Qem Qac QN QJ QU Qcp Qaz QaO Qab.
Import QbPr QbPs Qx8 Qbs QaB QdV QaT Qaf Qav.
Import extra.
Import QbYT Q5Q QbOy QT9 QcD Qayi Qag.
Import Q8d QQf Qat QaB QcE Qgh.

Import QcLJ Qadd QgD QcC.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout := (Ycs bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition Ya1Q(s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj s tx 32=Word storage /\ Yd5 s storage.
Theorem Yhyo(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->Ya1Q s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
Yau s ->Ya1Q t /\Yau t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=Yau(F:=F)).
set(P:=fun u:state 64 F=>exists v,mapped v /\Yx u=Yx v /\memaddrs u=memaddrs v /\be u=be v /\Ya1Q v /\kept v).
assert(Get:forall u,P u ->Ya1Q u /\kept u).
{ intros u(v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold Ya1Q,Yd5,Yj in *;rewrite Mem,Gl;auto 9|].
exact(YGe v u Data Dom Byte W). }
assert(Build:forall u,mapped u ->Ya1Q u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:YaNo P).
{ intros u v Mem Gl Dom Be(x & Mx & D & B & E & Invx & W);exists x;unfold Yx in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(YciX P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(YP _ _ _ _ Write Mu)|unfold Ya1Q,Yd5;rewrite Root;auto 8|].
exact(Yd89 u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:Y02 u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YQn u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma Yfn0(u v:state 64 F):
Yl v=Yl u ->Ya1Q u ->Ya1Q v.
Proof.
intros Frame(Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj(Yl v)tx 32=Word storage /\Yd5(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem Yhyp(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->Ya1Q s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Ywb,s)=(Some(panSem.Return ret),t) ->
Yau s ->Ya1Q t /\Yau t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaB _ _ s t ret(eq_refl:falls_through(Yyz(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(Y9z s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val
(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Yhyo en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(Yfn0 s en Entry Inv)A V Body(Yb8 s en Entry Links))as(I & W).
pose proof(eq_trans(Yjk _ _ _ _ End)Exit)as Last.
split;[exact(Yfn0 fin t Last I)|].
exact(Yb8 fin t Last W).
Qed.
End SenderCommit.
End QdHV.

Module QaOP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p.
Import QaQw Qav4 Q8d Qa8q QsQ Qbo.
Import QSd QaV1 QbeU.
Import QbrX QbnN QaeQ QaD QqA QcD.

Import QbD6 QdHU QdHV QgD QcC.
Theorem Yhyq input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ye6c start lower.
Proof.
intros D start U P out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut Links.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhyi input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut Links)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(YUW start price lower bo M(Yad _ _ _ D)U P Rp
ltac:(pose proof(YaH _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(YuZ input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia)Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(Yhyp bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)
as(Ifin & W).

exact(Yb8 fin t Exit W).
Qed.
End QaOP.

Module Qc7C.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QaFW QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.

Import QJ Qbj5 QabJ.

Import QbD6.

Import QaOP.
End Qc7C.

Module QaMt.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QaFW QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.

Import QJ Qbj5 QabJ.

Import QbD6.

Import QaOP.

Import QaN Qc7C QiK Qb7.
End QaMt.

Module QdHW.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QwD QbdE Qkq QvU QeP Qk4 Qazr QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qk8 Qx5 QG Qsq QwP QnM Qu4 Qju QkB QaFW QCK Qa13 QaBo QaTU QYT QZr QvS Qaa QuC Qms QFJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.


Import Qawd Qbp6 Qkg Qam QcC Qg6 QEz QaM Qn0.

Import QJ Qbj5 QabJ.

Import QbD6.

Import QaOP.

Import QaN Qc7C QiK Qb7.
Import QaMt.
End QdHW.

Module Q7Y.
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
Import Qgj Qmp Qfm Qhq Qku Qb2 QvS QwD QU Qkq Qb7 Qdh QuC QvU Qan Qej QanD QCK QQn QaJk QeP Qk4 QcB QkF QpZ Qai Qfr Qkx Qe6 Qfg Qeo QJ Qqh Qxd Qi1 QcY QN Qxj Qk8 Qih Qx5 QG Qsq QwP QnM Qu4 Qju QkB QdHW QadW Qms QFJ QSO Qam QdZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End Q7Y.

Module Qam5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qahh Qb2 QU Qan Qcw QbSI QanD QaZ Qbz QQ Qdb QP6 Qbt Qaf QJ QCk Qa8 QN Qih Qa3 QqT Qam QiK Qlz QdZ QNW.
Import QG QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition YcIz:=spine_route YbAi YaW.
Local Example pointer_after_beacon:unique_route YcIz YbAi YaW YaCY /\
preserved_slot_route(strlit "pl")YcIz YaW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yjhj {F}(start b:state 64 F)pl table count payload:
mapped start ->reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
YbIC start table count payload ->payload=pl.
Proof.
intros M R Pl(t & bs & At & Cell & _).
destruct pointer_after_beacon as[Origin Slot].
destruct(Ye9 _ _ _ _ _ _ Origin(proj1 M)At)as(other & Hit & Path).
pose proof(YfZ start other b(proj1 M)Hit R)as ->.
unfold Ya in Cell,Pl.
rewrite(YLz _ _ _ _ _ _ _ Origin Slot(YN _ _(proj1 M)_ _ R)Path),Pl in Cell.
now injection Cell.
Qed.
End Qam5.

Module QAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qiw Ql7 QeH Qbbc Qau Qaj QaL QaD QQ Qsf Qc6c Qab Qai QJ QaWX Qei Qaa QN Qa3 QG Qad QbpZ Qawu Qam Qae.
Import Qal9 Qn0 Qbk Qbi QbG Qct QcG Qd8 QbtJ QFT Qah Qax Qdc Qaf Qao.
Open Scope N_scope.
Local Abbreviation fresh := Qal9.fresh_tx_call.
Local Abbreviation rest := (YdF false).
Definition Yb42:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"verify_stateless_new_payload"]).

Definition YiRV:=Eval vm_compute in call_closure 5000[](Qdc.callees fresh).
Definition fresh_member f:=existsb(fun k=>bool_decide(k=f))YiRV.
Example edit_room_checks:
forallb(Qah.entry_ok(strlit "ts")Yb42)(functions guestAst)=true /\
keeps_key(strlit "ts")Yb42 rest=true /\
YBT rest=true /\
forallb(YaE YeXM fresh_member)(functions guestAst)=true /\
excludes_site YeXM fresh_member fresh=true /\
YeXM Yar=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
End QAD.

Module QvH.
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
Import QaA Qiw QEY Qas QaU QaL QeP QQ QbZ Qdv Qdy Qbt Qab Qaf Qao QJ QgA QhK Qa8 Qaa QN Qa3 QG QqT Qam.
Open Scope N_scope.




Local Example wrapper_lookup:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst Ybe YsE.







Import Qag Qh5 QaR QaG QJz.
Import QeH Qah Qba.
Lemma Ycql {F}(s t:state 64 F)p r log:
code s=Yi ->keeps_key(strlit "journal")Ydm p=true ->
evaluate(p,s)=(r,t) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals t)(strlit "journal")=Some(ValWord log).
Proof.
intros C Check Run J.
rewrite(Yao _ _(proj2(proj1 journal_globals_fixed)) (p,s)C Check _ _ Run);exact J.
Qed.

Definition YaEb {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Lemma Ye6S {F}(s t:state 64 F)bo:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YaEb s bo ->YaEb t bo.
Proof.
intros G D E(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & J & Tables).
exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first.
split;[rewrite(f_equal snd G : globals t=globals s);exact J|].
exact(Yz3 s t _ _ _ _ _ _ _ _ _ _ _ _ G D E Tables).
Qed.
End QvH.

Module QZ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbL Qbe QT QU QbXD Qa0U QaU Qdy Qat Qd9 Qao QJ Qag QvH Qcv Qa8 QN Qa3 QbpY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Definition Yajw(args:list(exp 64)):=panLang.Call(Some(None,None))(strlit "create_ether")args:prog 64.
Definition Ycmf:=Qdy.invokes_name(strlit "create_ether").
Definition Ygdb(p:prog 64):=match p with
|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "create_ether")
|_=>false end.


Import extra.
Lemma YfRs {F}(s t:state 64 F)x ret:code s=Yi ->Ya s(strlit "x")x ->
evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C X E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yfgn en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf6 no_reads YgZ Yg8A eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.

Definition YcNg f:=bool_decide(f=strlit "udiv_small5") || arithmetic_reader 5 f.
Lemma Yikc {F}(s t:state 64 F)f args body ls rt rv:
YcNg f=true ->code s=Yi ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->Yx t=Yx s.
Proof.
intros Check C Enter Run;apply Bool.orb_true_iff in Check as[Div|Read].
- apply bool_decide_spec in Div;subst f;destruct Enter as(vs & _ & L & _);rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "udiv_small5")=Some([(strlit "x",One)],(Yh guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(x & _ & Val & ->).
exact(YfRs(set_locals ls(dec_clock s))t x rv C Val Run).
- destruct(YAp _ _ _ _ _ _ _ _ Read C Enter Run)as(Mem & G).
unfold Yx;now rewrite Mem,G.
Qed.
Fixpoint credit_path(p:prog 64):bool:=match p with
|Dec _ _ _ q=>credit_path q
|DecCall _ _ f _ q=>negb(bool_decide(f=strlit "create_ether")) && YcNg f &&credit_path q
|Seq a(Seq b rest)=>Ygdb a && Ygdb b &&
match collect_sites Ycmf rest with nil=>true|_=>false end
|_=>false end.
End QZ7.

Module QZQ.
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
Import alignment.
Import QaHS QaB QY QT Q8d QaS1 QZ QQ Qab Qaf QJ Qac Qag QvH Qe4 Qbs Qbf QN Qad Qbo Qam Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Definition Y3G {F} bo(word:word_lab 64)(s:state 64 F):=
YaEb s bo /\Yj s bo 32=word.

Lemma YgdP {F} bo word(s t:state 64 F):
Yl t=Yl s ->Y3G bo word s ->Y3G bo word t.
Proof.
intros E(Group & Slot);split.
- exact(Ye6S s t bo(f_equal(@Yx F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Group).
- unfold Yj in *;rewrite(f_equal(@memory 64 F)E : memory t=memory s);exact Slot.
Qed.

Lemma Ye6R {F}(s:state 64 F)bo hp:
YaEb s bo ->Yo s hp ->w2n bo+72<=w2n hp.
Proof.
intros(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & _ &
h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)Hp.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
exact(proj2(proj2(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto)))).
Qed.






Import QU QbL.
End QZQ.

Module Qa7u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qbuz QbnR Q56.
Import QbgL QaTV.
Definition YdiA(offset:N)(p:prog 64):=match p with
|Store(Op asm.Add[Var Global _;Const off])_=>negb(w2n off=?offset)
|_=>false end.
Definition YgIk offset p:=YaPq p || ((YbEG p &&YdiA offset p) ||
(region_store true p || (region_store false p || YbBw p))).


Lemma YgIl {F}(en:state 64 F)bo offset(value:word_lab 64)p:
offset+8<=88 ->
code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<dimword 64 ->YdiA offset p=true ->
YbEG p=true ->YEH Yar en(fun st=>holds(Yij(bo+n2w offset)%w value)(memory st))p.
Proof.
intros Small C Bo BoundBo Different Mark;destruct(YdoU p Mark)as(off & op & xs & -> & Bound).
intros s t r At E Good Held.
pose proof(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite <-(n2w_w2n off);apply Ydy;rewrite K;exact Bo. }
apply(holds_local(Yij(bo+n2w offset)%w value)(memory s)(memory t));[|exact Held];intros a ->.
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity. }
destruct(Yxb s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(YbE _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n off)in Eq;rewrite !Yq in Eq by lia.
unfold YdiA in Different;apply negb_true_iff in Different;apply N.eqb_neq in Different;lia.
Qed.
End Qa7u.

Module QalK.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.

Local Example receipt_invoke_path:
prefix_target Yov[]YsE=Some Ydd.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi guestAst Ybe YsE.
End QalK.

Module Qc7D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNy Ql7 QY QSW QZ QaL QeP QQ Qa7u Qaf QJ QalK QvH QOM Qa8 Qaa QN Qa3 Qad Qam QSt Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Definition settlement_writer f:=bool_decide(f=strlit "create_ether").
End Qc7D.

Module QdHX.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QY QT QU QaS1 QZ QaD Qge QQ Qab QJ QZQ QvH Qie QaGw QCQ QaG QN Qad.
Import QeH Qah.
Import Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Section Journal.
Context {F:Type}(root:panLang.prog 64)(start:state 64 F)(bo:word 64)(saved:word_lab 64).
Local Abbreviation P:=(Y3G bo saved).
Hypothesis Map:mapped start.






End Journal.
End QdHX.

Module Q0s.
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
Import alignment.
Import QJn Qht QeH Qah Qau QaU Qaj Qbk QQ Qsf QCG Qai Qaf QJ QdHX QZQ Qaa QN QG Qawu Qam.
Import Qc8 Qba Qb4 Qdl Qa6 Qaz Qby Qas QaG QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import SourceSemantics Parameters.
Definition Ybp4 {F}(s:state 64 F)bo:=
exists bs pl rows n arr tx log buf msg fence first,
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\ w2n log+YH<=w2n bo /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yah bs tx /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) /\
w2n(YE bs)+64<=w2n bo.

Theorem Yg5C input ctxt s0 k en bo lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
forall p u word,reached Yar en p u ->Y3G bo word u ->
Ybp4 u bo.
Proof.
intros D start U P Root Time Bo p u word Visit(Group & Slot).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D)).
pose proof(Yad _ _ _ D)as B.
destruct(YTw _ _ start en lower ProofBatch0119.Qawu.transaction_output_observer M B U P
Root Time)as(other & init & Name & Init & Ptr & To);rewrite Bo in Name;injection Name as <-.
destruct(YeCH start init bo M B Init Ptr)as(key & j & KeyLo & Below & Stable).
destruct(Stable _ _(Yn _ _ _ _ _ _ To Visit))as(J & Capacity & _).
destruct Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof Tables as(hp & old & fresh & warm & H & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
rewrite Journal in J;injection J as <-.
destruct output_workspace_checks as(_ & _ & _ & Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad Init)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ To Visit))as Full.
destruct(YCZ input ctxt s0 k st p u bs tx D Reach Full Bs Ts Pos)as(otherlog & Lo & Hi & Entry).
pose proof(YN _ _(proj1 M)_ _ Reach)as Cs.
pose proof(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Cs
(proj1(proj1 journal_globals_fixed))Full))as StableJ.
rewrite Journal,Entry in StableJ;injection StableJ as <-.
pose proof(YlI bs ltac:(lia))as StartKey.
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(base & BG & Sk).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
exists base,pl,rows,n,arr,tx,log,buf,msg,fence,first.
refine(conj Tables(conj _(conj Hi(conj Below(conj Journal(conj Capacity(conj(conj StartKey _) (conj _ _))))))));try lia.
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs StableKey Full));exact Sk.
Qed.
End Q0s.

Module QcME.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qbe QY QT QP5 QaqP QU Qax Qdl QZ QQ Qdc Qbc QeV Qab Qd7 Qac Qag Qaf Qao Qaq6 QJ Qbv QaG QQ3 QN Qaq Qar Qaz Qby QaO Qad Qam QaT Qae.

Import QcK8 QcK6 QcK7 Qah Qmy QzM QaL.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Abbreviation sk_make := (Yh guestFn_sk_make).

Example clear_record_checks:
forallb(entry_ok(strlit "ts")Yds7)(functions guestAst)=true /\
keeps_key(strlit "ts")Yds7 clear_storage=true /\
forallb(entry_ok(strlit "sk_buf")Yds7)(functions guestAst)=true /\
keeps_key(strlit "sk_buf")Yds7 clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaE Y7E in_clear)(functions guestAst)=true /\
reached_prefix_check Y7E in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
End QcME.

Module QdHY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QP5 QaqP QU QaD QQ Qab Qac QJ Qjo Qmy QaGw QaG QzM QQ3 Qaq Qar QaO Qad QaT.

Open Scope N_scope.

Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem Yij9 {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
YA bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(YZb en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(Yx9 s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:YR bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
exact(YjU s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run bo 72 a
Low ltac:(lia)ltac:(lia)((proj1(YeZ _ _))Apart _ _ Own)
Cell).
Qed.

Theorem Yij5 {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n log+YH<=w2n bo ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
YA bo 72 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Below Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(YVF en s tx(proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(Yayf clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yx9 inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:YR bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct(Bounds _ _ Own)as(Low & Len & Top).
assert(Disjoint:Yat(fun b len=>b=bo /\len=72)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Yu7 inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(YazG row bo 72 a Disjoint Cell)).
unfold YA in Cell;apply Writes;[left;lia|lia].
Qed.
End QdHY.

Module QdHZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QY QT Qah QP5 QaQ9 QcME Qax Qdl QaD QQ Qa6 Qdc QeV Qd7 QJz Qaf Qao Qaq6 QJ QeR Qac Qag QdHY QaG QN Qaq Qaz QaZ4 Qby Qeu Qam Qng QaT QAy.
Open Scope N_scope.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation table_set := (Yh guestFn_htab_set).
Local Abbreviation journal_del := (Yh guestFn_jdel).
Local Abbreviation sk_make := (Yh guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdc.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(YaE Y7E in_clear)(functions guestAst)=true /\
reached_prefix_check Y7E in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
Yeu(strlit "htab_set")=true /\Yeu(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem Yij0 {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbS en bs tx ->YbT en tx ->
(forall spec,List.In spec tx_rows ->YfH en tx spec) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n(YE bs)+64<=w2n bo ->w2n log+YH<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
forall a,YA bo 72 a ->memory t a=memory en a.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 a Cell.
set(buf:=YE bs)in *.
destruct(Yatm en t ret(proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- exact(f_equal(fun d=>fst d a)Early).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(Yam _ _ ClosedSk _ _ _ _(proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>memory z a=memory en a).
assert(Same:forall u v,Yx v=Yx u ->P u ->P v).
{ intros u v Data Old;unfold P in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(reached_prefix_sound Y7E in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en YHn caller(proj1 Map)(reached_root _ _)eq_refl At eq_refl).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(Ydf _(@YbP F 10)p Good u v out
(YN _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YN _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@YbP F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcG u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(YbIk en u p(strlit "htab_set")args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(Yz3 u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
unfold P;rewrite(Yij9 en z v bs pl rows n bo arr tx log builder msg fence first rv a Map Rz AtBody Run Cell);exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcG u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(Yai u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjn z v buf rv Code(Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(_ & Words).
unfold P;rewrite Words.
* exact Live.
* right;unfold YA in Cell;lia. }
destruct(YbIk en caller YHn(strlit "jdel")Y4w
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity)eq_refl)as(Tables & _ & _ & _ & Whole & _).
assert(TablesZ:R z0)by exact(Yz3 caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Tables).
assert(Outer:Yj z0 tx 32=Yj en tx 32).
{ change(Yj(Yl z0)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(Ym2 en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yij5 en z0 last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Below Seen0 Eval Cell).
change(memory(Yl z0)a=memory en a);rewrite Entry;exact Prefix.
Qed.
End QdHZ.

Module Q64.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT QcGb Qbwv QcF9 QaQ9 QaD QQ Qa6 QJz QeR Qac Qag QaG QN Qaq Qaz QaZ4 Qby QaO Qeu Qng QaT QAy.

Import Q0s QvH QdHZ QZQ QZ Qas Qab QaYM Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation journal_del := (Yh guestFn_jdel).


Definition Ybdq {F}(s:state 64 F):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
YbS s bs tx /\YbT s tx /\
(forall spec,List.In spec tx_rows ->YfH s tx spec).

Theorem YijY {F}(s t:state 64 F)bo saved ret:
mapped s ->Ybp4 s bo ->Ybdq s ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
Y3G bo saved s ->Y3G bo saved t.
Proof.
intros M(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Fields Run(Group & Slot).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Fields bs tx Bs Ts)as(Reads & Floor & Links).
pose proof(Ye6R s bo hp Group Ptr)as Fit.
split.
- exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;split.
+ exact(Ycql s t clear_storage _ log(proj1 M)eq_refl Run J).
+ exact(proj1(YgWP s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Run)).
- unfold Yj;rewrite(Yij0 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
M Tables Reads Floor Links Order Key Before After J Cap Buffer Gap Run);[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Q64.

Module QdH0.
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
Import alignment.
Import Qiw QY QT QaS1 QQ Qab Qaf Qao QJ QZ7 QZQ QvH Qc7D Qbs Qa8 QN Qa3 Qam.
Import Q64.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).

Definition credit_live {F} bo(s:state 64 F):=YaEb s bo /\Ybdq s.

Definition Yjkq {F}(s:state 64 F)bo:=
forall site u args ps sh val last,
lreach Yex s site u ->YJ site(strlit "create_ether")args ->
QJ.entry_call u(strlit "create_ether")args credit_body ps sh ->
let entry:=set_locals ps(dec_clock u)in
evaluate(credit_body,entry)=(Some(panSem.Return val),last) ->
YaEb entry bo ->Ybdq u ->
Y3G bo(Yj entry bo 32)last /\Ybdq last.

Local Lemma Yij3:exists pars,FLOOKUP Yi(strlit "create_ether")=Some(pars,(credit_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem joint_return {F}(s:state 64 F)bo:
mapped s ->Yjkq s bo ->
forall site u args body ps sh val last,
lreach Yex s site u ->YJ site(strlit "create_ether")args ->
QJ.entry_call u(strlit "create_ether")args body ps sh ->
evaluate(body,set_locals ps(dec_clock u))=(Some(panSem.Return val),last) ->
credit_live bo u ->Y3G bo(Yj u bo 32)last /\Ybdq last.
Proof.
intros M Leaves site u args body ps sh val last Visit Here Enter Run(Group & Fields).
pose proof(Yac _ _ _ _ Visit)as At.
pose proof Enter as(xs & _ & L & _).
destruct Yij3 as(pars & Fn).
pose proof(Yai u _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn L)as ->.
set(entry:=set_locals ps(dec_clock u))in *.
pose proof(Ye6S u entry bo eq_refl eq_refl eq_refl Group)as Initial.
exact(Leaves site u args ps sh val last Visit Here Enter Run Initial Fields).
Qed.
End QdH0.

Module QaOQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import QaB QY Qah QU QKS QaNh QaU Qa2T Qfl Qb3t Qba Qbv6 QbCp Qbk QaZ QabG QciF QdB Qd9 Qaf QaVV QJ Qaa QN Qb2I QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem Ykqp input ctxt s0 k before st raw q t bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YoP before ->
reached QG.entry_call start YavZ st ->Ya st(strlit "raw")raw ->
reached YoP before q t ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
w2n(raw+n2w 32)%w+27<=w2n bs.
Proof.
intros D start At Rst Raw To Name.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0060.QaNh.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(Yft _ _ _ Closed _ _ _ _ C Good Bad At)as(p & h2 & Mark & To2 & Path).
pose proof(Yc9 Yav0 _ _ _ _ C To2 Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ To2)as Ch.
destruct location_keys_checked as(_ & _ & Names & _).
rewrite(proj2(Yam _ _ Names _ _ _ _ Ch
(eq_refl:keeps_key(strlit "bs")Ydm Yyk=true)
(Yn _ _ _ _ _ _ Path To)))in Name.
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C To2)as(u & Site & Route).
destruct(YcBh input ctxt s0 k u D Site)as(si & pl & block & Si0 & O & P & B & Fl0 & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(YaBw u h2 pl arr n(YN _ _ C _ _ Site)P Arr Count ltac:(lia)Route)as(_ & Mem & G & _ & _ & Loc).
destruct(YbsZ input ctxt s0 k u D Site)
as(i & payload & fin & b & _ & Si1 & Pl1 & _ & _ & Room & Gap & _ & _ & Bg & Limit).
unfold Ya in Si1,Pl1;rewrite Si0 in Si1;injection Si1 as <-;rewrite P in Pl1;injection Pl1 as <-.
rewrite G,Bg in Name;injection Name as <-.
assert(Si:Ya h2(strlit "si")si)by(unfold Ya;rewrite Loc;exact Si0).
assert(Obj:memory h2 si=Word pl)by(rewrite Mem;exact O).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YdOQ start st C Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YaJe start en3 C En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(YddQ start h3 h2 C To3 To2)as ->.
destruct(YpR h2 _ _ _ _ _ _ _ _[ValWord si] (YN _ _ C _ _ To2)Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold Ya in Si3;cbn[set_locals locals]in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YexI input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
clear - G' Room Gap Limit;lia.
Qed.
End QaOQ.

Module QOp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbXD QaU Qao QJ QZ7 Qa8 QN Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Import extra.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition sender_operand:exp 64:=Var Local(strlit "sender").
Definition Ybry:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)]).
Definition YaUw name:exp 64:=
panLang.RStruct[RField 1(Var Local(strlit name));RField 2(Var Local(strlit name));
RField 3(Var Local(strlit name));RField 4(Var Local(strlit name))].
Local Example credit_sites:
collect_sites Ycmf Yex=
[Yajw[sender_operand;YaUw "gra"];Yajw[Ybry;YaUw "tf"]].
Proof. vm_compute;reflexivity. Qed.

Lemma Yika {F}(s:state 64 F)e amt ps sh(P:word 64->Prop):
code s=Yi ->
QJ.entry_call s(strlit "create_ether")[e;amt]credit_body ps sh ->
(forall key,eval s e=Some(ValWord key) ->P key) ->
exists key,Ya(set_locals ps(dec_clock s))(strlit "addr")key /\P key.
Proof.
intros C(vs & Args & L & _)Provide.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s e)as[v|]eqn:V;[|discriminate Args].
destruct(eval s amt)as[w|]eqn:W;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:Test in L;[injection L as Eps Er;subst ps sh|discriminate L].
apply Bool.andb_true_iff in Test as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys Shape Tail];subst x y xs ys.
destruct v as[[key]|fs|ty fs];try discriminate Shape.
exists key;exact(conj eq_refl(Provide key eq_refl)).
Qed.
End QOp.

Module QPN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU QbXD QaU Qao QJ QZ7 Qa8 QN Qa3.
Import QOp Qcw QdP Qag.
Import Qnt QDM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.
Import extra.

Local Definition sender_site:=Yajw[sender_operand;YaUw "gra"].

Local Definition Yg24(p:prog 64):bool:=
match p with
|Seq _(Seq(Call _ f(Var Local k::_))_)=>bool_decide(f=strlit "create_ether") &&bool_decide(k=strlit "sender")
|_=>false end.

Local Example sender_order:collect_sites Yg24 Yex=[].
Proof. vm_compute;reflexivity. Qed.

Lemma Ycay {F}(s v:state 64 F)args next rest:
lreach Yex s(Seq(Yajw args)(Seq(Yajw next)rest))v ->
sender_site<>Yajw next.
Proof.
intros Site Eq;unfold sender_site,Yajw in Eq;injection Eq as <-.
pose proof(QbXD.selected_lexical_site _ _ _ _ _ Site
(eq_refl:Yg24(Seq(Yajw args)(Seq sender_site rest))=true))as InSite.
rewrite sender_order in InSite;contradiction.
Qed.




Definition credit_address {F}(s:state 64 F)(key:word 64):=
forall bs tx,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
w2n key+27<=w2n bs+80 \/exists msg fence first,YiV s bs tx msg fence first key.
End QPN.

Module QHq.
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
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import QcT QaB Qafj QgF QY Qah QbH Qau QGI QaLR Qaj QaN QaIO QQ Qai Qaf QJ Qo4 QaOQ Qqh QOp QPN Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q5Y QKS Qab.
Definition YbGB {F}(start:state 64 F)lower:=
Yawr start lower /\ YaoV start lower.

Definition YesU {F}(en u:state 64 F):=
forall env,FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->
Yj u env 32=Yj en env 32.
End QHq.

Module Qzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaZ Qbz QQ QRh Qbt Qaf QJ QaH6 QHq QalC Qa8 Qaa QN QG QSO Qam QiK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.

Local Example settled_scope:route_root_checks[binding_tail](Ya3x "used_before_refund")Yar=true.
Proof. vm_compute;reflexivity. Qed.

Definition YavA {F}(start en site:state 64 F)bo arr pl rows n bs ws:=
Yk8 bo arr pl rows n bs(fun c=>c=ws)site /\
YjUS start site bo arr pl rows n bs ws /\
Yk4 site bs bo /\YesU en site.

Lemma YcmR {F}(start en s:state 64 F)lower:
mapped start ->reached QG.entry_call start Yar en ->
reached Yar en Yex s ->lower<=clock s ->
exists site ls ret val,
reached Yar en Ydd site /\lower+1<=clock site /\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One /\
evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),ret) /\
lower<=clock ret /\s=set_var(strlit "out")val(set_locals(locals site)ret).
Proof.
intros M R Site Time.
destruct(YasZ _ _ _ _ _ _ _ _ settled_output_route settled_scope(proj1 M)R Site)
as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R At))as C.
destruct(YoS _ _ _ _ _ _ _ _ c u settled_output_route C Edge)
as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
pose proof(evaluate_clock _ _ _ _ Returned)as T;change(clock z<=clock c-1)in T;change(lower<=clock z)in Time.
exists c,ls,z,val;split;[exact At|split;[lia|exact(conj Entry(conj Returned(conj Time eq_refl)))]].
Qed.
End Qzg.

Module Qarg.
Import QTu.
Import QLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import ffi.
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
Import ListNotations.

Import Ql7 QY QU QahM Qan QZ Qaj QaL QQ Qab Qai QJ QAD QdH0 Qc7D QalK Qw8 QTd Qa8 Qaa QN QG Qad QbpZ Qam QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.







Import QHq Qzg.
End Qarg.

Module Q9I.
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
Import Qdm Qb2 QgF QY QT Qah QahM Qb7 Qdh Qck QZ Qaj QaN Qalw QaS6 QQ QLf Qab Qai Qaf QJ Qac Qqh Qaa QN QG Qckr QcJR QbJ QMI Qagm.
Import QUZ Qej.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition Ykzj(start:state 64 HostMemory.HostMemory)lower bo:=
forall call u ls fin rv args,let sys:=set_locals ls(dec_clock u)in
((call=Yk3 /\reached QG.entry_call start YaW u) \/
(call=Yhl /\ exists b z,reached QG.entry_call start YaW b /\
evaluate(Yk3,b)=(None,z) /\reached YkD b Yke u /\
Yl u=Yl z /\clock u<=clock z)) ->
call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args ->
Yyx args u sys ->
reached QG.entry_call start call u ->reached call u body sys ->
Yl sys=Yl u ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YOr start sys lower(bo+n2w 32)%w /\
forall v w,reached body sys YeX v ->
evaluate(Ybk,v)=(None,w) ->Yj w bo 32=Yj v bo 32.
End Q9I.

Module Qaok.
Import QTu.
Import QLS.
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
Import words.
Import asm.
Import alignment.
Import Qab QaQF Qaa QZ Qdb QalD Qadi Qqz QciG QgF Qah QY QeK.
Import Qb2 Qb0 Qkg QU Qb7 Qau QEz QpB Qiu Qan QckX Qb4q QcvW Qaj QaN QaD QaaC QQn QaJk QaM QQ QakZ QpZ Qai Qn0 Qc1 QJ QZ3 Qa8 QN QG Qaz Qad Qam QiK Qjh Qamq QbrY QaLp QNW Qae.
Import Q0H Qly QET.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qzg QaWh QSO.
Import QCA.
Theorem Ykyz input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=Yk8 bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
mapped first ->YbO first bo arr pl rows n bs ws ->Yahg start first bs pl rows n bo arr ->
Ypp start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->YhA first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YhA first bo arr pl rows n bs ws u ->YhA first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
caller_path YmV Ylo a Yeo e ->caller_path YmV Ylo a(YdF false)mid ->
lower<=clock a ->Yo a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a /\Y06 e) ->
forall en sc,reached QG.entry_call start Yar en ->reached Yar en Ydd sc ->lower<=clock sc ->
Yd9a start en sc lower bs arr /\
(88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->
Yk4 en bs bo ->YavA start en sc bo arr pl rows n bs ws) /\
inv sc /\YYW start sc bo arr pl rows n bs ws bo /\
(FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
w2n(YE bs)+52<=w2n bo ->Yj sc bo 32=Yj en bo 32).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
assert(EnvS:forall pre mid e,reached QG.entry_call start Yar pre ->inv pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
caller_path YeW Yeo e(YdF false)mid ->lower<=clock e ->
YbGh e bs pl rows n bo arr bo /\Y06 e /\Ybq8 e bs /\YbEX e lower).
{ intros pre mid e Rpre _ Fresh Path Time.
exact(YdxZ input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
}
intros en sc Ren Visit TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct receipt_index_checks as(Ex & Check & _).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Ren))Visit eq_refl)as Way.
rewrite Ya02 in Way.
destruct(Y0Q _ _ _ _ _ _ Way YgY8)as(mid & Fresh & Route).
pose proof(YfzF YNC Yov _ _ _ _ Route Yfu7 YgVd)as Path.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YbZ6 start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(YYb start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(_ & InvSite & _ & e & PathE & TimeE & FrameE & _ & Older & RowFrame & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
split.
{ destruct(YqQ input ctxt s0 k b lower D U P TimeB Beacon)as(other & hdr & block & count & _ & _ & Sp & Pl & _).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as <-.
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call en)
by(eapply reached_child;[exact Ren|apply seq_left_run]).
destruct(YaCF start en mid lower bs pl rows n bo arr ws M B U P
ltac:(lia)Fsite Fresh(proj2 Ien ws eq_refl)Rows)as(Keep & Gap).
refine(Yhx3 input ctxt s0 k en mid e sc first lower bs pl rows n bo arr ws(fun c=>c=ws)
D U P _ Path _ RowFrame).
{
assert(LowCell:forall c,c=ws ->w2n c+8<=w2n bs)by(intros c ->;exact Low).
exact(conj Ren(conj Fresh(conj PathE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed(conj Sp
(conj(ex_intro _ ws eq_refl)(conj LowCell(conj Ien(conj(eq_trans Keep Word)Gap))))))))))))). }
exists en,mid;refine(conj Ren(conj Fresh(conj PathE(conj Path(conj TimeE(conj _(conj FrameE Older))))))).
exact(Yhyb input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Ren Fresh PathE TimeE Mf Catalog Receipt Seed Sp Low Ien(eq_trans Keep Word)Gap). }
split.
{ intros Bs88 KeyLo KeyBound Gap.
destruct(Yf4K input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge Bs88 KeyLo KeyBound BoArr Gap)
as(GapE & Interval & env & hp & KeepE & Floor & Fit & Hp & _ & Loc).
split;[exact InvSite|split;[split|split]].
- exact(Cat(YE bs)ltac:(lia)ltac:(lia)
(conj(YjAx e bs pl rows n bo arr Interval)(conj RS IR))Cnt ws eq_refl).
- exact(proj2(proj2(Loc _ _ Visit))).
- exact(RowFrame _ GapE).
- intros other Named;rewrite(proj1(Loc _ _(reached_root _ _)))in Named;injection Named as <-.
exact(eq_trans(Older _ _ Hp Floor Fit)KeepE). }
split;[exact InvSite|].
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|].
intros Bo Key.
destruct(YcSa input ctxt s0 k first en mid e lower bs pl rows n bo arr ws
D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu) (fun iter Ti Ri=>proj1(Spans iter Ti Ri))
Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_ & _ & Kept & _).
assert(Re:reached Yar en Yeo e).
{ rewrite Ya02;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ PathE)].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YdjU _ _ start e lower environment_after_block M B U P
(Yn _ _ _ _ _ _ Ren Re)TimeE)as(out & hp & NameE & Hp & Front & Floor).
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Men)
(eq_refl:keeps_key(strlit "bo")YnH Yar=true)Re)),Bo in NameE;injection NameE as <-.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & _ & Rcs & End & _).
assert(Offset:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yj;rewrite(Older hp(bo+n2w 32)%w Hp ltac:(lia)ltac:(lia));apply Kept;lia.
Qed.
End Qaok.

Module Q4y.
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
Import Qb7 Qrg QW0 QeC Qwp QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS QtO Qd2 Qc4 Qpv Qac QPr Qbs Qav Qc0 Qbi Qdh Qej Qdm Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import Qly Qrg Qn7 QgA Qbb Qbx Qcb Qar Qbm QcV Qmu QhW Qaq QaL.

Import QbW QazF Qg6 Qjc Qa4 Qbf QeE QaO Qmy Qb5 QaT Qa9.
Import lemmas.
Lemma Ylgr {F}(s t:state 64 F)bs pl rows n bo arr c hp top:
YbO s bo arr pl rows n bs c ->Yo s hp ->Yo t top ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Y42 s t hp bs ->
YcB s bs ->YcB t bs.
Proof.
intros((_ & PlLo & PlEnd & _) & _ & Ix & _)H T Grow Dom Byte Keep(h1 & item & P & (D & Cell) & R & W).
destruct Ix as(h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _).
unfold Yo in H,Ptr,P;rewrite H in Ptr,P;injection Ptr as <-;injection P as <-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Bind In)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q items)by(rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Fresh & Apart).
pose proof(YaO s hp q Fresh)as Ready.
assert(E:item=q).
{ apply(Ya6 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaC record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact T|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yj in *;rewrite Keep;[exact Cell| | |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp top q Grow);apply(Yed s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof(Yc1 s hp q b len Fresh Seg)as(Lower & Roof).
pose proof(Apart bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as A.
pose proof(proj1 Fresh);unfold YS in A;unfold sourceBase in *;apply Keep;lia.
Qed.
End Q4y.

Module QdH1.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QG QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK Qwk.
Open Scope N_scope.

Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.


Import Qb2 Qdm QJe QSO Q4y Qg6 QdD.
Import finite_map.

Import Qdh Qo4 Qcv QQM Qaxa Qbu Qag Qb2 Qej QVe Qkg QaM.
Import string.
Import mlstring.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

 

Theorem YhWJ(start b initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(Q:state 64 HostMemory.HostMemory->Prop):
let J:=fun s=>mapped s /\YbO s bo arr pl rows n bs ws /\Q s in
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
(forall u v,reached QG.entry_call start Qc1.fresh_tx_call u ->
lower<=clock u ->evaluate(Qc1.fresh_tx_call,u)=(None,v) ->
YbO u bo arr pl rows n bs ws ->Q u ->Q v) ->
(forall u v,mapped u ->evaluate(YvQ,u)=(None,v) ->
YbO u bo arr pl rows n bs ws ->Q u ->Q v) ->
reached QG.entry_call start YaW b ->J b ->
(forall bret,evaluate(Yk3,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached YkD b Yke h ->
(exists z,evaluate(Yk3,b)=(None,z) /\clock h<=clock z /\Yl h=Yl z) ->
evaluate(Yhl,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached QG.entry_call start(Seq YeU Ygg)initial ->lower<=clock initial ->J initial.
Proof.
intros J M B U P Frame Fresh Anc R Jb BeaconJ HistJ Site Time.
assert(Same:forall u v,Yl v=Yl u ->J u ->J v).
{ intros u v E(Mu & C & G);split;[change(mapped(Yl v));now rewrite E|split].
- exact(YyQ u v bo arr pl rows n bs ws Mu E C).
- exact(Frame u v E G). }
destruct(YNz start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(YfZ start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(YxG _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yk3 YqL)b)in Way.
destruct(YzM YmJ _ initial b Yk3 YqL eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration YmJ _ initial bret(strlit "lasth")One Yank(Seq YEv Yke)eq_refl NextB)as(val & Arg & Valid & More).
destruct(YzM YmJ _ initial _ YEv Yke eq_refl More)as(h & Hash & History).
change(caller_path YmJ(Seq YeU Ygg)initial(Seq Yhl Yib)h)in History.
destruct(YzM YmJ _ initial h Yhl Yib eq_refl History)as(hret & Run & Tail).
assert(Rb:reached YkD b YqL bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkD b Yke h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkD b Yib hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:Yl h=Yl(set_var(strlit "lasth")val bret)).
{ exact(YBX(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(BeaconJ bret Beacon ltac:(lia)Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh(ex_intro _ bret(conj Beacon(conj(ltac:(lia):clock h<=clock bret)SF)))Run ltac:(lia)Jh)as Jhret.
refine(proj2(Yf8h _ b initial _ _ _ J Same _ Tail history_tail_checked(YN _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(Yn _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(Ydnf p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as(Mu & C & G);split;[exact(YP _ _ _ _ Run1 Mu)|split].
+ exact(YaBh start u v lower bo arr pl rows n bs ws M B U P ltac:(lia)Visit Run1 C).
+ exact(Fresh u v Visit ltac:(lia)Run1 C G).
- destruct Old as(Mu & C & G);split;[exact(YP _ _ _ _ Run1 Mu)|split].
+ exact(Yeyw u v bo arr pl rows n bs ws Mu Run1 C).
+ exact(Anc u v Mu Run1 C G).
Qed.
End QdH1.

Module Qc7E.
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
Import lemmas.
Import alignment.
Import QcH Qos Qb0 QY Qah Qb7 Qn7 QWl Qmb Qax Qan QQ QpZ Qai Qaf QJ Qac QeW QNF QN Qar QG Qmd Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yini(start s t:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Ypd s ->evaluate(Ypd,s)=(Some(panSem.Return rv),t) ->
YbO s bo arr pl rows n bs c ->YdZ start s bs arr ->YdZ start t bs arr.
Proof.
intros M B U P Cut At Run C(hp & world & item & Ptr & Work & Cache & Place & Gap).
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
destruct(YbdE start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)At H ltac:(lia)Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Work as(Low & _).
pose proof(Ykw s h world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yh4 s t h top world item Cache Grow _ Dom Byte _).
+ exact(Yao(strlit "ws")Ynx(proj1 decoder_keeps_ws)(Ypd,s)(YN _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
+ intros b len a Reg[L R];specialize(Fit b len Reg);apply Older;lia.
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Older;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(proj2(Yb4M s t bs pl rows n bo arr c h _ C H Dom Byte Older Sep)).
Qed.

Definition YbHB(start first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws s :=
YhA first bo arr pl rows n bs ws s /\YdZ start s bs arr.

Lemma YiYG(start first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws en:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->
YbHB start first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->YbHB start first bo arr pl rows n bs ws u ->
YbHB start first bo arr pl rows n bs ws v) ->
reached QG.entry_call start Yar en ->lower<=clock en ->YbHB start first bo arr pl rows n bs ws en.
Proof.
intros M B U P Seed Body At Cut.
set(I:=YbHB start first bo arr pl rows n bs ws).
assert(Frame:forall u v,Yl v=Yl u ->I u ->I v).
{ intros u v E(G & Cache);split.
- exact(Yarl first bo arr pl rows n bs ws u v E G).
- change(YdZ start(Yl v)bs arr);rewrite E;exact Cache. }
refine(Yb7M start lower I Frame _ Body en M At Cut Seed).
intros u v rv Site Run T((Mu & [Out Cat] & Word & Rows) & Cache).
split;[|exact(Yini start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Cache)].
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YdqZ start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E & End).
split;[exact(YP _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
- exact(YdqY start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
- intros c C;exact(YcNI start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
Qed.
End Qc7E.

Module Qarh.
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
Import lemmas.
Import alignment.
Import Qb2 Qb0 Qkg QT Qb7 Qau QJe Qaj QaN QQ QpZ Qai QJ QNe Qc7E QeW QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YfyD(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=YhA b bo arr pl rows n bs ws in
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->lower<=clock init ->
guard init ->YdZ start b bs arr ->YdZ start init bs arr) /\
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->YdZ start u bs arr ->YdZ start v bs arr).
End Qarh.

Module Qap8.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QdH1 Qdm Qb2 Qdh Qej QQ QpZ Qai QJ Qac Qqh Qarh QeW QsX QG Qam.
Open Scope N_scope.

Import finite_map.

Import string.
Import mlstring.
Local Opaque evaluate guestAst.

Definition Ydlv(b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=YhA b bo arr pl rows n bs ws in
(forall z,evaluate(Yk3,b)=(None,z) ->lower<=clock z ->guard z) /\
(forall h v,reached YkD b Yke h ->
(exists z,evaluate(Yk3,b)=(None,z) /\clock h<=clock z /\Yl h=Yl z) ->
evaluate(Yhl,h)=(None,v) ->lower<=clock v ->guard h /\guard v).

Definition YfyC(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=YhA b bo arr pl rows n bs ws in
let Q:=fun s=>YdZ start s bs arr in
(forall z,evaluate(Yk3,b)=(None,z) ->lower<=clock z ->guard b ->guard z ->Q b ->Q z) /\
(forall h v,reached YkD b Yke h ->
(exists z,evaluate(Yk3,b)=(None,z) /\clock h<=clock z /\Yl h=Yl z) ->
evaluate(Yhl,h)=(None,v) ->lower<=clock v ->guard h ->guard v ->Q h ->Q v) /\
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->Q u ->Q v).

Theorem YhSz(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YaW b ->
w2n bs<=w2n arr ->YhA b bo arr pl rows n bs ws b ->
Ydlv b lower bo arr pl rows n bs ws ->
YfyC start b lower bo arr pl rows n bs ws ->YfyD start b lower bo arr pl rows n bs ws.
Proof.
intros M B U P R Before Gb(Beacon & Hist) (BeaconStep & HistoryStep & Tx).
split;[|exact Tx].
intros initial Site Time _ First.
refine(proj2(proj2(YhWJ start b initial lower bo arr pl rows n bs ws
(fun s=>YdZ start s bs arr)M B U P _ _ _ R
(conj(proj1 Gb)(conj(proj2(proj1(proj2 Gb))ws eq_refl)First))_ _ Site Time))).
- intros u v E C;change(YdZ start(Yl v)bs arr);rewrite E;exact C.
- intros u v Visit T Run C;exact(YiR3 start u v lower bo arr pl rows n bs ws M B U P T Visit Run C Before).
- intros u v Mu Run C;exact(YhB7 start u v bo arr pl rows n bs ws Mu Run C Before).
- intros z Run T(_ & _ & Cache);pose proof(Beacon z Run T)as G.
exact(conj(proj1 G)(conj(proj2(proj1(proj2 G))ws eq_refl)(BeaconStep z Run T Gb G Cache))).
- intros h v Rh Prior Run T(_ & _ & Cache).
destruct(Hist h v Rh Prior Run T)as(Gh & Gv).
exact(conj(proj1 Gv)(conj(proj2(proj1(proj2 Gv))ws eq_refl)(HistoryStep h v Rh Prior Run T Gh Gv Cache))).
Qed.
End Qap8.

Module QbZr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Q7N Qlq Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.


Import QaRd QYY QbTI Qa4 Qaq Qar QbM.

Import QbTJ.
Theorem YjB9(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YKt s t.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as <-.
refine(Yd7o s t hp top index H Top(proj1 Span)Ix Name Dom Byte
(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
intros b len a P0 Cell.
pose proof(proj2(Yc1 s hp index b len Ix P0))as End.
specialize(IndexGap b len P0);unfold YA in Cell;unfold YS in IndexGap.
apply Write;[lia|];intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbZr.

Module Qa17.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import Q7N Qlq Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.

Theorem Ykhb(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
forall bound,YdE s dir(YOb bound) ->
YdE t dir(YOb bound).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own bound Reads.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as <-.
refine(Ykhj s t dir bound hp top parts records zones index Reads Dir Name Ix
(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte
(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\YS b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(YmL _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Yc1 s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YA in Cell;unfold YS in Space;apply Write;[lia|].
intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qa17.

Module Qc7F.
Import QbZr.
Import QYS.
Import Qa17.
Import QUD.
Import QuY.
Import Qahu QZl.
Import QqZ Q8z Qf3 QbW Qcb.
Import Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.

Theorem YjCE(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YdZ start s bs arr ->
(forall hp world item,Yo s hp ->YbR s hp world item ->
forall b len,YV item b len ->~YA b len(packet+n2w 40)%w) ->
Ylq s dir ->YEi s bs ->YcuC s bs arr packet ->Yb0K t bs arr /\Ylq t dir /\
((forall tab,FLOOKUP(globals t)(Yae true)=Some(ValWord tab) ->
w2n tab+88<=w2n packet) ->YEi t bs /\forall key,YdLZ s bs arr packet key ->Ydqg t bs arr key) /\
(forall key,(forall w q,YaA s w q ->YiD bs key q) ->
forall h w q,Yo t h ->YbR t h w q ->YiD bs key q).
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h & world & item & Ptr & Work & Cache & Place & Gap)Apart Seed Header Registry.
pose proof(YjB9 start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own)as MarkIx.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(Ykw s hp world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }

assert(Initial:sourceBase<=w2n world).
{ refine(N.le_trans _ _ _ _ Low);vm_compute;discriminate. }
assert(After:YbR t top world item).
{ refine(Yh4 s t hp top world item Cache(proj1 Span)_ Dom Byte _).
- exact(Yao _ _(proj1 decoder_keeps_ws)(Yon,s)
(YN _ _(proj1 M)_ _ Site)YeIy _ t Done).
- intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YA in Cell;lia|].
apply Write;[unfold YA in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)]. }
pose proof Catalog as FullCatalog.
destruct Catalog as(h & parts & records & zones & old & fresh & index & PH & Dir & _ & _ & _ & _ & _ &
Name & _ & _ & Ix & _ & _ & _ & _ & _ & _ & DirGap & IndexGap).
unfold Yo in PH;rewrite H in PH;injection PH as <-.
assert(LiveS:YaA s world item).
{ exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))). }
split.
{ refine(YjCt start s t lower packet hp rv bs arr world item M Base U P Site Out H Valid Done Cut ltac:(lia)LiveS _ _ Registry).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros other bound Reads.
pose proof Reads as(_ & _ & _ & _ & (_ & Tab & _) & _).
rewrite(proj1(proj2 Dir))in Tab;injection Tab as <-.
exact(Ykhb start s t lower rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns
Sponge M Base U P Site Out Done Cut Tables FullCatalog Msg Ext Own bound Reads). }
split;[|split].
3:{ intros key Safe h w q _(World & (_ & SlotQ) & _ & _ & Rq).
destruct After as(Wt & (_ & St) & _ & _ & R).
rewrite Wt in World;injection World as <-.
assert(q=item).
{ refine(Ya6 t h top q item(YaO _ _ _ Rq)
(YaO _ _ _ R)_);rewrite St in SlotQ;now injection SlotQ. }
subst q;exact(Safe world item LiveS). }
2:{ intros EarlyIndex.
assert(New:YaA t world item).
{ exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
split.
2:{ intros key Pending w q Q.
destruct(live_cache_unique t world item w q New Q)as(-> & ->).
refine(Pending t hp H(Ygnk start s t lower packet hp rv M Base U P Site Out H Valid Done Cut ltac:(lia)EarlyIndex)
MarkIx(Names _(or_intror(or_intror(or_introl eq_refl))))_ Dom Byte Write world item LiveS).
intros p Hp;unfold Yo in Hp,Top;rewrite Top in Hp;injection Hp as <-;exact(proj1 Span). }
refine(YjCL start s t lower packet hp rv bs world item M Base U P Site Out H Valid Done Cut ltac:(lia)Header LiveS _ EarlyIndex).
exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))). }
refine(YdkZ s t dir hp top parts records zones index world item Seed _ _ Dir Name Ix
(path_mapped _ _ _ _ M Site)Top(proj1 Span)Dom Byte
(Names _(or_intror(or_intror(or_introl eq_refl)))) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))_).
- exists hp;exact(conj H(conj Al(conj Max(conj Initial Cache)))).
- exists top;exact(conj Top(conj AlTop(conj(proj2 Span)(conj Initial After)))).
- intros b len Piece a Cell.
assert(Space:w2n b+len<=w2n hp /\YS b len packet(w2n stop-w2n packet)).
{ destruct Piece as[P0|P0].
- exact(conj(proj2(proj2(YmL _ _ _ _ _ _ Dir b len P0)))(DirGap b len P0)).
- exact(conj(proj2(Yc1 s hp index b len Ix P0))(IndexGap b len P0)). }
unfold YA in Cell;unfold YS in Space;apply Write;[lia|].
intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc7F.

Module QaDW.
Import QYS.
Import QUD.
Import QuY.
Import QZl Qrk.
Import QqZ Qew QcH QcX.
Import Qnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Import QAS Qc7F QZC QoQ QjG Qc4 QbM QdJ.
Local Opaque evaluate guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ygnq(start sys:S)bs arr :=
exists before mark packet dir,reached body sys YeX before /\
Ya before(strlit "out")packet /\evaluate(Ybk,before)=(None,mark) /\
YdZ start mark bs arr /\Ylq mark dir /\YEi mark bs /\YcuC mark bs arr packet /\
(forall buf,FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
YdLZ mark bs arr packet buf /\forall w q,YaA mark w q ->YiD bs buf q) /\
forall hp world item,Yo mark hp ->YbR mark hp world item ->
forall b len,YV item b len ->~YA b len(packet+n2w 40)%w.

Theorem Yjkm(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->YOh sys fin rv bs pl rows n bo arr cell ->
Ygnq start sys bs arr ->YdZ start fin bs arr /\Yb0K fin bs arr /\exists dir,Ylq fin dir /\
((forall buf tab,FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
FLOOKUP(globals fin)(Yae true)=Some(ValWord tab) ->w2n tab+88<=w2n buf) ->
YcHE sys fin bs arr) /\
(forall buf,FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->
forall hp w q,Yo fin hp ->YbR fin hp w q ->YiD bs buf q).
Proof.
intros M Base U P Root Run Cut Sponge Merge(u & v & out & dir & Ru & Out & Ev & Cache & Layout & Header & Registry & Order & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(YGy sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold Ya in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys Yon mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yhv _ _ _ _ Inc);exact Packet).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Ident:dir=directory).
{ destruct Layout as((_ & _ & _ & _ & _ & (_ & A & _) & _) & _).
destruct Safe as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & B & _) & _).
rewrite A in B;now injection B. }
subst dir.
split.
- change(YdZ start(Yl fin)bs arr);rewrite RetFrame.
exact(YeIn start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart).
- destruct(YjCE start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart Layout Header Registry)as(Saved & End & Storage & Key).
split;[exact(YeyY last fin bs arr RetFrame Saved)|].
exists directory.
split;[exact(Ybol last fin directory RetFrame End)|split].
{ intros Bound;apply(YeaT last fin sys sys bs arr RetFrame eq_refl).
assert(Low:forall ix,FLOOKUP(globals last)(Yae true)=Some(ValWord ix) ->
w2n ix+88<=w2n packet).
{
intros ix Name;destruct Geo as[BufKey _ _ _ _ BufEnd _].
specialize(Bound buf ix BufKey).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)RetFrame:globals fin=globals last)in Bound.
specialize(Bound Name).
destruct Gr as(_ & _ & _ & _ & _ & _ & _ & _ & Tx & Fence & _);lia. }
destruct(Storage Low)as(Stored & Archive);split;[exact Stored|].
intros key Name;exact(Archive key(proj1(Order key Name))). }
intros key Name hp w q.
change(Yo(Yl fin)hp ->YbR(Yl fin)hp w q ->YiD bs key q).
rewrite RetFrame;exact(Key key(proj2(Order key Name))hp w q).
Qed.
End QaDW.

Module QUw.
Import QYS.
Import QUD.
Import QuY.
Import QZl.
Import QqZ Qew QcX Qad.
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
Import Qdm Qb2 QT Qdh Qan Qej QOo QQ QpZ Qai Qaf QJ Qac Qqh QeW QAS Qap8 Qaa QN QG QUZ Qagm QadW QSO Qam.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition history_cache_origin(b u:state 64 HostMemory.HostMemory)args :=
(reached YkD b Yke u /\
Yhl=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args /\
exists z,evaluate(Yk3,b)=(None,z) /\clock u<=clock z /\Yl u=Yl z).

Definition Yhe7(b u:state 64 HostMemory.HostMemory)args :=
(u=b /\args=Yk9) \/history_cache_origin b u args.

Definition YfyA(origin:state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->list(exp 64) ->Prop) (start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
let guard:=YhA b bo arr pl rows n bs ws in
(forall u args ls rv fin,let sys:=set_locals ls(dec_clock u)in
origin b u args ->Yyx args u sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
guard sys ->guard fin ->YOh sys fin rv bs pl rows n bo arr ws ->
YdZ start sys bs arr ->Ycpe start sys bs arr) /\
(forall u v rv,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v ->YdZ start u bs arr ->YdZ start v bs arr).

Definition Yefg :=YfyA Yhe7.
Import Qnw.
Import Q7r.
Definition Yggf(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws :=
YfyA(fun b u args=>history_cache_origin b u args /\YcTk u bs arr)
start b lower bo arr pl rows n bs ws.

Import Qaxy Qah QbO3 Qmd Qabe QbJ.

Import QaDW Qcn.
Lemma YfYX(start sys:state 64 HostMemory.HostMemory)bs arr:
code sys=Yi ->YaMo start sys bs arr ->
YdZ start sys bs arr ->Ygnq start sys bs arr.
Proof.
intros M(before & mark & packet & At & Packet & Inc & Cache)
(_ & world & item & _ & Work & (Name & _) & _).
assert(Workspace:forall ws,FLOOKUP(globals mark)(strlit "ws")=Some(ValWord ws) ->Yba start ws).
{
assert(Visit:reached body sys Yon mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
intros ws W;rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit)),Name in W.
injection W as <-;exact Work. }
destruct(Cache Workspace)as((CacheAt & Gap) & dir & Layout & Header & Registry & Order).
exists before,mark,packet,dir;exact(conj At(conj Packet(conj Inc(conj CacheAt(conj Layout(conj Header(conj Registry(conj Order Gap)))))))).
Qed.

Lemma YdvB(start sys:state 64 HostMemory.HostMemory)bs arr:
code sys=Yi ->YaMo start sys bs arr ->
YdZ start sys bs arr ->Ycpe start sys bs arr.
Proof.
intros M Mark Cache.
destruct(YfYX start sys bs arr M Mark Cache)as(before & mark & packet & dir & At & Packet & Inc & Cached & _ & _ & _ & _ & Gap).
exists before,mark,packet;exact(conj At(conj Packet(conj Inc(conj Cached Gap)))).
Qed.

 
Lemma YeyP(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->w2n YF<=w2n bs ->
YdZ start b bs arr ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
Yyx Yk9 b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
YaMo start sys bs arr /\YOh sys z rv bs pl rows n bo arr ws) ->
forall u args,history_cache_origin b u args ->lower<=clock u ->YcTk u bs arr.
Proof.
intros M B U P Site Sponge Cache First u args(_ & _ & z & Run & Time & Frame)Cut.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached YaW b Yk3 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
destruct(YX8 b z Yk9(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site At))Run)
as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock b))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Reach))as Root.
assert(T:lower<=clock fin)by exact(N.le_trans _ _ _ Cut Time).
destruct(First ls rv fin Ent Root Done T)as(Mark & Join).
destruct(Yjkm start sys fin rv lower bs pl rows n bo arr ws M B U P Root Done T Sponge Join
(YfYX start sys bs arr(YN _ _(proj1 M)_ _ Root)Mark Cache))
as(_ & Saved & dir & Layout & Header & Order).
split;[exact(YeyY fin u bs arr Frame Saved)|].
assert(Key:FLOOKUP(globals fin)Ybz=FLOOKUP(globals sys)Ybz).
{ exact(Yao _ _(proj1 builder_key_checks)(body,sys)
(YN _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Done). }
exists dir;split;[exact(Ybol fin u dir Frame Layout)|split].
{ intros Bound;refine(YeaT fin u sys u bs arr Frame _ _).
- rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Key.
- apply Header.
intros buf tab K I;apply(Bound buf tab);
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);[now rewrite Key|exact I]. }
intros key Name hp w q.
change(Yo(Yl u)hp ->YbR(Yl u)hp w q ->YiD bs key q).
rewrite Frame.
refine(Order key _ hp w q).
rewrite <-Key,<- (f_equal(@globals 64 HostMemory.HostMemory)Frame:globals u=globals fin);exact Name.
Qed.

Lemma YhS8(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws:
code start=Yi ->
(forall ls rv z,let sys:=set_locals ls(dec_clock b)in
Yyx Yk9 b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
YaMo start sys bs arr) ->
(forall u args,history_cache_origin b u args ->lower<=clock u ->YcTk u bs arr) ->
Yggf start b lower bo arr pl rows n bs ws ->
Yefg start b lower bo arr pl rows n bs ws.
Proof.
intros M First Layout(Later & Tx);split;[|exact Tx].
intros u args ls rv fin sys Origin Entry Root Run Time G G' Joined.
destruct Origin as[(-> & ->)|History].
- exact(YdvB start sys bs arr(YN _ _ M _ _ Root)(First ls rv fin Entry Root Run Time)).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock fin<=clock u-1)in Ct.
exact(Later u args ls rv fin(conj History(Layout u args History ltac:(lia)))Entry Root Run Time G G' Joined).
Qed.

Theorem Yhfa(start b u v:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x args:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->w2n YF<=w2n bs ->
Yefg start b lower bo arr pl rows n bs ws ->
Yhe7 b u args ->
reached QG.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
lower<=clock v ->YhA b bo arr pl rows n bs ws u ->
YhA b bo arr pl rows n bs ws v ->
Yk4 u bs bo ->memory u x=memory b x ->
Yafm start lower bo arr pl rows n bs ws x b u args ->
YdZ start u bs arr ->YdZ start v bs arr.
Proof.
intros M Base U P Sponge(Steps & _)Origin Site Run T Gu Gv Eu W Writers Cache.
destruct(YX8 u v args(YN _ _(proj1 M)_ _ Site)Run)as(ls & rv & fin & Done & -> & Reach & Ent).
set(sys:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
pose proof(Yarl b bo arr pl rows n bs ws u sys eq_refl Gu)as Gs.
pose proof(Yarl b bo arr pl rows n bs ws(set_locals(locals u)fin)fin eq_refl Gv)as Gf.
destruct(Writers ls rv fin Ent Root Gs Eu W Done T)as(_ & Join & _).
change(YdZ start(Yl u)bs arr)in Cache.
pose proof(Steps u args ls rv fin Origin Ent Root Done T Gs Gf Join Cache)as Inc.
change(YdZ start(Yl fin)bs arr).
exact(YdBN start sys fin rv lower bs pl rows n bo arr ws M Base U P Root Done T Sponge Join Inc).
Qed.

Theorem YhSy(start b:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws x hargs:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->w2n YF<=w2n bs ->
reached QG.entry_call start YaW b ->
Yk4 b bs bo ->
Yafm start lower bo arr pl rows n bs ws x b b Yk9 ->
Yhl=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
(forall h,reached YkD b Yke h ->Yafm start lower bo arr pl rows n bs ws x b h hargs) ->
(forall z,evaluate(Yk3,b)=(None,z) ->lower<=clock z ->Yk4 z bs bo /\memory z x=memory b x) ->
Yefg start b lower bo arr pl rows n bs ws ->YfyC start b lower bo arr pl rows n bs ws.
Proof.
intros M Base U P Sponge R Eb Beacon Ah Hist Return Steps.
split;[|split;[|exact(proj2 Steps)]].
- intros z Run T Gb Gz.
destruct beacon_call_shape as(Sb & Ab).
assert(At:reached YaW b Yk3 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run,At.
exact(Yhfa start b b z lower bo arr pl rows n bs ws x Yk9 M Base U P Sponge Steps
(or_introl(conj eq_refl eq_refl))(Yn _ _ _ _ _ _ R At)Run T Gb Gz Eb eq_refl Beacon).
- intros h v Rh Prior Run Tv Gh Gv.
pose proof Prior as(z & Bz & Tz & Eq).
pose proof(evaluate_clock _ _ _ _ Run).
destruct(Return z Bz ltac:(lia))as(Ez & Wz).
assert(Eh:Yk4 h bs bo)by(change(Yk4(Yl h)bs bo);rewrite Eq;exact Ez).
assert(Wh:memory h x=memory b x)by(change(memory(Yl h)x=memory b x);rewrite Eq;exact Wz).
assert(At:reached Yke h Yhl h).
{ change(reached(Seq Yhl Yib)h Yhl h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
rewrite Ah in At,Run.
exact(Yhfa start b h v lower bo arr pl rows n bs ws x hargs M Base U P Sponge Steps
(or_intror(conj Rh(conj Ah Prior)))(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ R Rh)At)
Run Tv Gh Gv Eh Wh(Hist h Rh)).
Qed.
End QUw.

Module QTE.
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
Import Qbj5 Qawd QbDQ QgF QbR QeH Qkg Qem QT Qah QU Qau QEz Qan Qame QaU Qaj QaN Qba QaD Qbk QaM QQ Qcs QD2 Q9G QakZ Q3b QQL Qae8 QaV0 QSd QqA QDw Qai Qa9R Qn0 Qaf Qc1 QJ QIR QbZb Qaa QN Qaq QaQw QaeQ QG Qaz Qam QcC.
Import QLS.
Open Scope N_scope.

Import QTu QCA Q0H QK9 QLS QdI.

Definition YJg(site:state 64 HostMemory.HostMemory):=
forall bs tx log,FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n log ->w2n log+YH<=w2n tx ->
Yep tx log site.

Theorem Yi9Q input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ydg5 start lower ->(exists e,YEz start site e lower) ->
Yau site ->YJg site.
Proof.
intros D start U P Index(e & Via & pre & mid & first & b & pl & rs & n & bo & arr & ws & cells & Path)
SiteLinks bs tx log Bs Ts J Low Before.
split;[exact SiteLinks|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yi9K input ctxt s0 k pre mid e first lower b pl rs n bo arr ws cells D U P Path
(Index pre mid e first b pl rs n bo arr ws cells Path))as Owner.
refine(Yhye start site e lower tx log M Via Low Before _).
destruct Via as(_pre & _mid & _ & _ & _ & _ & _ & Heap & Frame & Older).
destruct(Yhx6 e site bs tx Frame Heap Older ltac:(lia)Bs Ts SiteLinks)as(Fields & Bound).
refine(conj Fields(conj Bound(Owner tx log _ _))).
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys(strlit "ts") (or_introl eq_refl));exact Ts.
- destruct Frame as(_ & _ & _ & _ & WarmKeys).
rewrite <-(WarmKeys(strlit "journal") (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact J.
Qed.
End QTE.

Module QV5.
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
Import QU QOp QPN QME QcP QaG QN Qnt QHF Qad.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import alignment.

Theorem YaTk {F}(s:state 64 F)bs tx msg fence first fence' first' left key:
YaR s bs tx msg fence first left ->
YiV s bs tx msg fence' first' key ->
YaR s bs tx msg fence first(fun b len=>left b len \/(b=key /\len=24)).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Active & Unique & Bounds)
(_ & right & (h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds') & Own).
pose proof(Y2c s h _ _ Active)as Group.
unfold Yo in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(YuV s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|[-> ->]];[exact(Bounds b len I)|exact(Bounds' key 24 Own)]]].
split;[|exact(proj2 Active)];intros item I;split;[exact(proj1(proj1 Active item I))|].
intros b len d size[L|[-> ->]]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)key 24 d size Own Seg)].
Qed.
End QV5.

Module QUf.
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
Import QaA Qas QaD QsS Qag QgA QaR QN Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yazo(base:word 64->N->Prop)(key b:word 64)n:=
base b n \/ (b=key /\n=24).
End QUf.

Module QbK0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA QgD QbM Qas QY QU QbC QhX QQ Qi9 QaQ Qbt Qab QJ Qac QaC8 Qic Q4L QcP QaR Qbo QcC Qsw QahH QaBj.
Open Scope N_scope.

Theorem YgCI {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=Yag owns packet stop in
let Inv:=fun u=>YZ u bs tx msg fence first more /\
YlH u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\table_heap_frame s en packet stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en /\
(Inv mid ->Inv t /\(Yau mid ->Yau t) /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YbK8 s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room & Layout & Span96 & Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(YaeV s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(YfV mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr & Cat).
destruct(Yd6d post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G & C & Words).
split;[exact(YfV last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
split.
{ intros Links;apply(Yb8 last t Final).
exact(YgCN post last packet(ValWord packet)bs tx msg fence first more(w2n stop-w2n packet)
(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Result
(Yb8 mid post Post Links)). }
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End QbK0.

Module Q2t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QaA QgD QbM Qas QY QU QbC QhX QQ Qi9 QaQ Qbt Qab QJ QaW Qac QaC8 QbK0 Qic QhK QcP Qa8 Qaa QaR QG Qad Qbo QcC Qsw QbaS.
Import QaG9 QyV.
Open Scope N_scope.

Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YbvX(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid ->Yau en ->Yau mid.

Definition YbLT(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
Yj entry msg 24=Word(n2w 0) ->(forall key,List.In key YqZ ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybe entry YdI route ->registered route ->
registered last /\(Yau route ->Yau last) /\forall a,watch a ->memory last a=memory route a.

Theorem Ycvw(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
Ya s(strlit "msg")msg ->Yra s msg ->Yj s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yo s packet ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->YbjF start lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first owns watch) ->
(sourceBase<=w2n ptr ->YbvX s msg tx log buf dir floor fence first owns watch) ->
YbLT s msg tx log buf dir floor fence first owns watch ->
Yau s ->Yau ret /\
exists stop,YZ ret bs tx msg fence first(Yag owns packet stop) /\
YlH ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process PL Create Links.
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(YdLR s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Layout & Keys & GKeep & Init).
pose proof(YaN _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
End ltac:(lia)Msg Target Out Room Span Before Layout Keys Cell GKeep To Init)as(Last & Carry & Keep).
destruct(YfV last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr & Scan).
split.
{ apply(Yb8 last ret Frame).
apply Carry;exact(YaQb s route bs tx msg fence first packet stop owns Tables Layout Links). }
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(YgCI s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en & mid & frame & stop & To & Body & Msg & Room & Span & Layout & Keys & Init & Finish).
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End & Keep).
destruct(Finish End)as((Returned & Scan) & Carry & Tail).
split.
{ apply Carry;exact(PL Low en mid frame packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
Body ltac:(lia)Msg Room Span Layout Keys Init End
(YaQb s en bs tx msg fence first packet stop owns Tables Layout Links)). }
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.

End Wrapper.
End Q2t.

Module QVg.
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
Definition Ycvq {F}(start:state 64 F) (lower:N)(bo arr pl rows n bs ws:word 64)
(sc:state 64 F) (sc_ls:fmap mlstring(panSem.v 64)) (result:state 64 F) (value:panSem.v 64)
(obligation:state 64 F->word 64->word 64->word 64->word 64->word 64->word 64->N->word 64->word 64->(word 64->N->Prop)->(word 64->Prop)->Prop):=
let site:=sc in let ls:=sc_ls in let ret:=result in let val:=value in
forall key msg ptr tx log buf dir floor fence first,
let entry:=set_locals ls(dec_clock site)in
let owns:=Yazo(YOL(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr)key in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->
reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->
YaSO bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->
Ybt site log /\YbH bs tx log bo arr floor ->
YaR entry bs tx msg fence first owns ->Y7s site bs tx fence ->storage_before site tx fence ->YecV site bs bo ->
YaE3 site bs pl rows n bo arr tx log buf ws dir floor fence ->
YLR site msg fence first ->QMq.YMo site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->Yg4 site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YaqF site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs) ->
obligation entry ptr msg tx log buf dir floor fence first owns(YhJx site).

Import Q2t QcC QgD.
End QVg.

Module Qbcx.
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

Definition YlR5(start:S)lower bo arr pl rows n bs ws site ls ret val:=
Ycvq start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
YmE site bs pl rows n bo arr tx log buf msg fence first ->
YdZ start entry bs arr ->YdZ start ret bs arr).
End Qbcx.

Module QbD7.
Import Qaa.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import QaNu QDI Qcg QfO Q4I.
Import Qdy QbH QQg Qir QRY Qdb QaZ Qbz QbR Qbk Qct QbOG.
Import QeK Qn4 Qe4 QaW Qcvp Qa5o Qsf Qbs QaB Qe7 Qbu.
Import QbPh QbJ Qabe Qac Qav.
Theorem Yluq {F}(start w t:state 64 F)lower bo cell rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->w2n cell+8<=w2n bo+88 ->
reached QG.entry_call start Yg0 w ->FLOOKUP(globals w)(strlit "bo")=Some(ValWord bo) ->
evaluate(Yg0,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,(forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg) ->Yl en=Yl w ->reached Yg0 w Ybe en ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
memory z cell=memory en cell) ->
(forall en z out u v,reached Yg0 w YeX u ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
reached QG.entry_call start YeX u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->w2n cell+8<=w2n out ->evaluate(Ybk,u)=(None,v) ->lower<=clock v ->
memory v cell=memory u cell) ->
memory t cell=memory w cell.
Proof.
intros M B U P Small Root Name Run Time Wrapper Merge.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Self:reached Yg0 w Yat7 w)by(apply reached_root).
change(evaluate(Yat7,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:Yat7=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu)by reflexivity;rewrite Binding in Self,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Self Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock w))in *.
destruct(YCf en z val C Call)as(out & -> & Heap & _).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Local:reached Yg0 w YeX u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Here:reached QG.entry_call start YeX u)by(exact(Yn _ _ _ _ _ _ Root Local)).
rewrite system_incorporate_shape in Suffix.
destruct(YaB Ybk _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached QG.entry_call start Yon v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct(YedI start en lower M B U P(Yn _ _ _ _ _ _ Root En)ltac:(pose proof(evaluate_clock _ _ _ _ Call);lia))as(b & h & Bo & Hp & Room).
change(FLOOKUP(globals w)(strlit "bo")=Some(ValWord b))in Bo;rewrite Name in Bo;injection Bo as <-.
rewrite Heap in Hp;injection Hp as <-.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbI _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n cell+8<=w2n out).
{ lia. }
pose proof(YbRn start v last lower out _ rv M B U P AtMark Ov Older ltac:(lia)Mark)as Clean.
change(memory t cell=memory w cell).
rewrite(f_equal(fun s=>memory s cell)Frame : memory t cell=memory last cell),Clean.
rewrite(Merge en z out u v Local(Yn _ _ _ _ _ _ Root En)Call Here eq_refl eq_refl eq_refl O Older Inc ltac:(lia)).
assert(Arg:forall msg,Ya w(strlit "m")msg ->Ya en(strlit "msg")msg).
{ intros msg LocalMsg;cbn[extra.OPT_MMAP eval]in Args;rewrite LocalMsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _;reflexivity|discriminate Look]. }
exact(Wrapper en z out Arg eq_refl En(Yn _ _ _ _ _ _ Root En)Call Tz Name).
Qed.
End QbD7.

Module QbuT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QI8 Qaby Qdm Qdh Qac QvF.
Theorem YeBD input ctxt s0 k sys ptr key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord ptr) ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Member Target;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YeAA input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(YN _ _ C _ _ Visit)as Cs;destruct(YcDg key Member)as(Stable & _ & Kept & _).
rewrite(proj2(Yam _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Definition YgGi key:=
keeps_key key YC7(Yh guestFn_process_unchecked_system_transaction) &&
keeps_key key YC7 YqL && keeps_key key YC7 Yib.
Example previous_system_target_checks:forallb YgGi Ytp=true.
Proof. vm_compute;reflexivity. Qed.
End QbuT.

Module QdH2.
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
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp Q16.

Import QjX QcF Qan.
Theorem YltM {F}(start sys mid mark after second done_:state 64 F)target cell lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdR 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
112<=w2n owner ->88<=w2n cell ->w2n cell+8<=w2n owner ->memory done_ cell=memory sys cell.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtK start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(Ydvy start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
pose proof(YetP start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
assert(F2:older_words second done_ base).
{ apply(YdEl second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_ & _ & _ & K0);destruct F1 as(_ & _ & _ & K1).
rewrite(F2 cell Above Below);change(memory(Yl second)cell=memory sys cell);rewrite Frame;change(memory after cell=memory sys cell).
rewrite(K1 cell Above Below);change(memory(Yl mark)cell=memory sys cell);rewrite E;exact(K0 cell Above Below).
Qed.
End QdH2.

Module QdH3.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import QcDU.
Import QdH2.
Theorem YkRy input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists st last rv target tx log builder,Ya sys(strlit "target")target /\memory st cell=memory sys cell /\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
Ya st(strlit "addr")target /\w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV st bs pl rows n bo arr tx log builder /\exists result,Yl result=Yl last /\YayU sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init CellLo CellOld;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yb9r input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M(Yad _ _ _ D)At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YbPu _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaV second bs pl rows n bo arr tx log builder)
by(change(YaV(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Ybus second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post & Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(YcW second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaN _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st cell=memory sys cell)by(exact(YltM start sys mid mark after second st target cell lower tx h M(Yad _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End QdH3.

Module QdH4.
Import Qas.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import Qaby QhV QpR Qa8.
Import Qpo QpX.
Theorem Yhwa input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV st bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->w2n cell+8<=w2n bs ->memory last cell=memory st cell.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Member Bound CellOld.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(memory(Yl last)cell=memory st cell);now rewrite Eq.
- assert(MarkG:YaV en bs pl rows n bo arr tx log builder)by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Ya6e en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:YaV before bs pl rows n bo arr tx log builder)by(change(YaV(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Ycfw start sys key M(Yad _ _ _ D)Sys Member)as(p & post & nib & _ & Nib & Nlo & Sp & _ & Post & Look & _);rewrite Bound in Look;injection Look as <-.
assert(88<=w2n cell)by(assert(88<=w2n YF)by(vm_compute;discriminate);lia).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite <-(YlG _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)),
(proj2(Yam _ _(proj1 nibble_key_checked)YBU post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp & old & fresh & Hp & _ & Hi & BsFit & TxFit & _).
pose proof(Yn _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ cell=memory before cell).
{ apply(YjH before done_ cell rv(YN _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib cell lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yl last)cell=memory st cell);rewrite Exit;change(memory done_ cell=memory st cell);rewrite W.
change(memory(Yl before)cell=memory st cell);rewrite Next;change(memory fin cell=memory st cell).
rewrite(Kept(n2w 88)(w2n bs+80-88)cell);[change(memory(Yl en)cell=memory st cell);now rewrite Entry|left;unfold Ybp;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End QdH4.

Module QdH5.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import QcDV Qbb0 QC0 Qb4.
Import QdH3 QdH4 QpX.
Theorem YkRs input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target /\memory codefin cell=memory sys cell /\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup /\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target /\
w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV lookup bs pl rows n bo arr tx log builder /\YbTu sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder Member Bind Small CellOld.
destruct(YkRy input ctxt s0 k sys fin lower bs pl rows n bo arr ret cell D At U P Cut Run Base Bs Init Small CellOld)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(YcGI input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:YaV result bs pl rows n bo arr tx log builder)
by(change(YaV(Yl result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YWr start lookup next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:YaV lookup bs pl rows n bo arr tx log builder).
{ apply(Yab5 result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin cell=memory sys cell).
{ rewrite(YbBP lookup codefin bs pl rows n bo arr tx log builder cv cell(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep cell ltac:(lia));change(memory(Yl result)cell=memory sys cell);rewrite Final;change(memory last cell=memory sys cell).
rewrite(Yhwa input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv key cell D At Site U P G Floor Addr Low ltac:(lia)Read End Member Bind CellOld);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End QdH5.

Module QbD8.
Import QaA QCt Qbo.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import Qbq6 QalC QaWI Qdm Qir.
Import QdH5 QpX.
Theorem YkRE input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->88<=w2n cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log builder target,Ya sys(strlit "target")target /\memory wrapper cell=memory sys cell /\Yj wrapper msg 24=Word target /\reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last /\clock fin=clock last /\
Ya wrapper(strlit "m")msg /\(Yah bs tx /\w2n YF<=w2n bs) /\YaV wrapper bs pl rows n bo arr tx log builder /\exists fence first,YcR wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld.
destruct(YkRs input ctxt s0 k sys fin lower bs pl rows n bo arr ret key cell D At U P Cut Run Base Bs Init Floor Lo Member Bind CellLo CellOld)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Ydgw lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:YaV ready bs pl rows n bo arr tx log builder)by(change(YaV(Yl ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(YafW YFr YkT Yg0 ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaN _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Yada input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(YasZ _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par & Self & Path).
pose proof(YaED sys par(proj1 Ms)Self)as <-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(Ybad start wrapper msg target lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep cell ltac:(lia));change(memory(Yl ready)cell=memory sys cell);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y3n ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YaHT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End QbD8.

Module QcMF.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4 QaL.

Import alignment.
Import QI9 Qbf Qb5 QjX QdD Qc1 QaT QFq.
Import Qbx.



Import QbKz Qcp QbHa Qa76 Qip QuF.

Import QfW QfN QbbT QbKA QgF Q2S.



Import QQg Qir QRY Qdy Qn4.

Import QiW QbJ Qabe Qbt.
Import QDg.
Import Qlz Qc0 Qqh QeK QaB Qat Qbs Qav Qxb.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition Yhy7:=match body with Seq _(DecCall _ _ _ _ tail)=>tail|_=>panLang.Skip end.
Local Lemma YluN {F}(en z:state 64 F)rv:
evaluate(body,en)=(Some(panSem.Return rv),z) ->clock z+2<=clock en.
Proof.
intros Run.
change(evaluate(Seq Yep4(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yhy7),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaB Yep4 _ en z rv eq_refl Run)as(mid & Fresh & Rest).
pose proof(YkY _ _ _ _ Fresh)as Nz.
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & sh & v & last & _ & _ & Call & _ & Eq).
pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock last<=clock en-1)in T.
assert(Tm:clock mid=clock last)by(rewrite Eq;reflexivity).
pose proof(YaoT _ _ _ _ _ _ _ _ Rest)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(args & p & locals0 & shape & val & result & finish & _ & _ & Code & End & ->).
pose proof(evaluate_clock _ _ _ _ Code)as Tc;change(clock result<=clock mid-1)in Tc.
pose proof(evaluate_clock _ _ _ _ End)as Te;change(clock finish<=clock result)in Te.
change(clock finish+2<=clock en);lia.
Qed.
End QcMF.

Module QaKn.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qdm Qb2.
Local Definition YhH1(p:prog 64):=match p with
|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "beacon_roots_address")
|_=>false end.
Local Example beacon_invocation_parent:unique_route[seq_first]YhH1 YaW Yk3.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yiuo {F}(start b:state 64 F):
code start=Yi ->reached QG.entry_call start Yk3 b ->reached QG.entry_call start YaW b.
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ beacon_invocation_parent C At)as(s & P & q & u & [= <-] & E & _ & <-).
rewrite(proj1 beacon_call_shape)in E.
destruct(seq_child_cases _ _ _ _ _ E)as[(_ & ->)|(Bad & _)];[exact P|discriminate Bad].
Qed.
End QaKn.

Module QbxD.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbn.
Import QaF7 QakO.
Import QanZ QcMF Qlz.
Theorem YkeQ input ctxt s0 k b en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)en ->
clock en=clock b-1 ->lower<=clock en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists bo,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\YeSM en bo.
Proof.
intros D start Visit At Tick Cut Prior Saved.
destruct(YbIo input ctxt s0 k en lower D(Yn _ _ _ _ _ _ Visit At)Cut Prior Saved)
as(b' & first & bo & B & F & Bo & Tables & [Same|Later]).
- subst first;exists bo;auto.
- assert(b'=b)by(exact(YfZ start b' b(evaluate_decls_functions _ guestAst s0 D)B Visit));subst b'.
destruct Later as(v & mid & tail & Call & Frame & Ct & R & Path).
pose proof(QcMF.YluN first mid v Call).
pose proof(YaH _ _ _ _ F);pose proof(YaH _ _ _ _ Path);lia.
Qed.
Import QaKn.
End QbxD.

Module QbAH.
Import Qbpd Qlz.
Import QaA QCt Qbo.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import QZ Qfy Qck.
Import QaG QfY QiW QbJ Qcg Qs1 QbK.
Import QbD7 QbuT QpX Qaby QaF7 QbD8.

Import QdF.

Import Qpr QvF QbxD QUw.
Import Qdm Qb2 QT Qdh Qan Qej QOo QQ QpZ Qai Qaf QJ Qac Qqh QeW QAS Qap8 Qaa QN QG QUZ Qagm QadW QSO Qam.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qdb Qdy QeA QF8 QFY QE8 QzB QFu QE3 QFt Qo8 Qnc Qi9 Qdv Qao.
Import Qalw.
 
Definition Yfur(start b:state 64 HostMemory.HostMemory)lower :=
forall ls rv fin,let sys:=set_locals ls(dec_clock b)in
Yyx Yk9 b sys ->reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
forall bo key cell,FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
YeSM sys bo ->List.In key Ytp ->
FLOOKUP(globals sys)key=Some(ValWord cell) ->
(forall pl,Ya b(strlit "pl")pl ->w2n cell+16<=w2n pl) ->
YOr start sys lower cell /\
(forall u v,reached body sys YeX u ->
evaluate(Ybk,u)=(None,v) ->memory v cell=memory u cell).
End QbAH.

Module QccJ.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qaby QhV QpR Qa8 Qcs QfN QfW Qad Qae Qip Qcp Qah ProtectedGlobal QU Qai Qaj Qau Qac Qaa QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qbpd Qlz Qb2 QeC Qan.
Import QpX QbuT.

 
Theorem YdBp input ctxt s0 k sys key cell p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
reached body sys p s ->exists nib,FLOOKUP(globals s)YaD=Some(ValWord nib) /\
w2n nib+64<=w2n cell /\w2n YF<=w2n cell.
Proof.
intros D start Root K Bind At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycfw start sys key M(Yad _ _ _ D)Root K)
as(x & post & nib & _ & Nib & Nlo & Sp & _ & Post & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
pose proof(YN _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite <-(YlG _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)),
(proj2(Yam _ _(proj1 nibble_key_checked)YBU post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.

Theorem Ygct input ctxt s0 k sys key cell lower en last hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached body sys after_block_read en ->Yo en hp ->w2n hp<=w2n Yy ->w2n cell+8<=w2n hp ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
memory last cell=memory en cell.
Proof.
intros D start Root K Bind U P At Hp Top Room Run Time.
destruct(YdBp input ctxt s0 k sys key cell _ en D Root K Bind At)
as(nib & Nib & Lo & Sp).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Site)as C.
apply(YjH en last cell rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib cell lower rv D Site Hp Top Room Nib Lo Sp U P Run Time).
Qed.
End QccJ.

Module QbPS.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qa1Q QfG QbNO QFA Qck QeC Qaq Qb5 Qaz Qby Qad QZ Qb2 QfW QfN Qcs.
Import QaN.
Import QccJ QpX Qbn.
Theorem YfV2 input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->
YbO sys bo arr pl rows n bs cell ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall name,List.In name Ytp ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory last cell=memory en cell.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut name Member Bind.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YdBp input ctxt s0 k sys name cell ext_body en D Root Member Bind Visit)
as(nib0 & N0 & Nlow & Sponge).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(W:YA base len cell).
{ unfold YA,len,base;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n YF)by(vm_compute;discriminate);lia. }
assert(Apart:w2n cell+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n cell)by(left;lia).
refine(proj2(Ycub bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st cell=memory en cell)D Out Ext(conj Tables Cat)
Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len cell R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group & _)TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len(or_introl R))as(_ & _ & Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
refine(eq_trans _ Seen).
exact(Ygct input ctxt s0 k sys name cell lower v z h ret
D Root Member Bind U P AtW Hp High ltac:(unfold YA in W;lia)Witness TimeZ).
Qed.
End QbPS.

Module Qc7G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Import QaO6 QbSs QfG Qb2 Qb7.

Import QbPS QpX.
Theorem Yiwc input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->
Yj s msg 24=Word target ->YbO sys bo arr pl rows n bs cell ->
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(Yaj post msg 152 first /\Yc8 post child msg) /\
YaR post bs tx msg fence first owns /\
forall name,List.In name Ytp ->FLOOKUP(globals sys)name=Some(ValWord cell) ->memory post cell=memory s cell.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct target 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:YfN ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(Yzl s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YbzX input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(Yzl ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yaj post msg 152 first /\Yc8 post child msg).
{ assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros keyName Member BindCell.
pose proof(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YPX ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(YfV2 input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys(Yn _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut keyName Member BindCell)as Saved.
change(memory(Yl post)cell=memory s cell);rewrite Frame;change(memory ef cell=memory s cell);rewrite Saved.
change(memory(Yl ent)cell=memory s cell);now rewrite En,Same.
Qed.
End Qc7G.

Module Qc7H.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGb QbCL Qsw QPB Qa6 QVo QfU.
Import QbGf QC0 Qm8 QqA Qby.
Import QbNL QrB QoD Qe4 QBX Qau QzA Qbo QbN Qgh.
Import QbGe.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB Qaf Qab Qaa.
Import Qb2 QbXf Qa1Q QfN QfW QaN Qbn Qb5 Qa0.
Import Qas.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0.
Import QbSt QbGf QbGe QC0 Qb5 Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
 
Import QbTs QccJ QpX.

Theorem Yjhc input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Yda(Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YA base len a ->(exists name,List.In name Ytp /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
refine(YeOo bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm & Catalog)End Ct.
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaH _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof Group as(h0 & os & fs & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Region)as(_ & _ & Top).
destruct Low as(name & Member & Bind).
exact(Ygct input ctxt s0 k sys name a lower en last h0 v
D Sys Member Bind U P AtW Hp Hi ltac:(destruct Word;lia)End Ct'). }
split.
- exact(YaCL input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yc6u input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YjgM input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Yda(Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YA base len a ->(exists name,List.In name Ytp /\FLOOKUP(globals sys)name=Some(ValWord a)) ->
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Owned Region Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(Yjhc input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a
Cover CellFit BufFit KeyFit D Owned Region Word Low Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YnF b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Group as(h0 & os & fs & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Region)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(YGD b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Y9E b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yjg5 input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
owns base len ->Yda(Ybp bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx base len ->YA base len a0 ->(exists name,List.In name Ytp /\FLOOKUP(globals sys)name=Some(ValWord a0)) ->
(w2n a0+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a0) ->
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(YjgM input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling base len a0
Cover CellFit BufFit ltac:(lia)D Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(YoV input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(YcGL code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Result.
change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qc7H.

Module Qc7I.
Import QEH QM5 QaA.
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
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr QaA3 Qawj.
Import QaoK QVo QPB.
Import QAY.
Import Qas Qbq QsF Qb1 QbSt QcEP Qsw QDw QaE QfU Qkj QaJ9 Qb2 Qbn Qap QawZ QY.
Import Qc7H QpX.
Theorem YioI input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=Yag parent key stop in
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch Yj8 copied ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YD dispatch child ->YdJ child ->YG child ->Yj dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->
Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
Yaj copied msg 152 first ->Yc8 copied child msg ->
YaR copied bs tx msg fence first owns ->YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YA base len a ->
(exists name,List.In name Ytp /\FLOOKUP(globals sys)name=Some(ValWord a)) ->(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(Yj8,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:Yaj copied child 168 first)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YF)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(YrT key stop parent Al Gap)]).
destruct(YetO copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(Yn _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YM0:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Scope(Yn _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YM0)
by(exact(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YM0 eq_refl(conj Gw Cw))).
pose proof(Yjg5 input ctxt s0 k out sys dispatch YM0 ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)base len a
(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D(or_introl(Cover base len(or_introl(or_introl Region)))) (or_introl Region)Word Above Apart Out Sys Scope
(Yn _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(Yn _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yl last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qc7I.

Module Qc7J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Import QaO6 QbSs QfG Qb2 Qb7.

Import QcEM QcEN QcEQ QbNO Qm8 QqA QaE Qb1 Qau.
Import Qc7G Qc7I QpX Qbn.
Theorem Yiwe input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->
Yj s msg 24=Word target ->YbO sys bo arr pl rows n bs cell ->
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
forall name,List.In name Ytp ->FLOOKUP(globals sys)name=Some(ValWord cell) ->w2n YF<=w2n cell ->w2n cell+8<=w2n msg ->memory t cell=memory s cell.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time name Member Bind Sp Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Yiwc input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(YaN _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yl t)cell=memory s cell);rewrite End;change(memory last cell=memory s cell).
rewrite <-(Prefix name Member Bind).
refine(YegM start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(fun x=>x=cell)M(Yad _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ cell eq_refl Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L;subst x.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(YoV input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(YuZ input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
set(base:=n2w 88:word 64).
set(len:=w2n bs+80-88).
assert(R:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len).
{ right;right;right;right;right;split;reflexivity. }
assert(Above:88<=w2n cell)by(assert(88<=w2n YF)by(vm_compute;discriminate);lia).
assert(W:YA base len cell).
{ unfold YA,len,base;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Apart:w2n cell+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n cell)by(left;lia).
exact(YioI input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len cell
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W(ex_intro _ name(conj Member Bind))Apart Above L Copy).
Qed.
End Qc7J.

Module QcMG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbtU QmN Qan Qa6 QaW.
Import QbCM Qap QaMQ QaE QAE QdH Qae.
Import Qcht QaN Qchu QfG Qb2 Qm8 QqA Qa1Q.
Import Qc7J QpX.
Theorem YfC3 input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->YbO sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->w2n YF<=w2n cell ->
(exists name,List.In name Ytp /\FLOOKUP(globals sys)name=Some(ValWord cell)) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
memory t cell=memory s cell) ->
YcC9 sys lower bs pl rows n bo arr cell(fun a=>a=cell).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell Sp(name & Mem & Bind)U P Prepared.
pose proof(Yn _ _ _ _ _ _ Out Sys)as Root.
refine(YfcD input ctxt s0 k sys lower bs pl rows n bo arr cell(fun a=>a=cell)
D Root U P _ _).
{ intros s t ch A E R C a Eq;cbn in Eq;subst a;exact(Prepared s t ch A E R C). }
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(YoV input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(YaH _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YaEF input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
intros a Eq Low;cbn in Eq;subst a.
exact(Yiwe input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out(Yn _ _ _ _ _ _ Sys Path)Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia)ltac:(lia)Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut name Mem Bind Sp Low).
Qed.
End QcMG.

Module QdH6.
Import QaN Qab Qafj QKS Qb7.
Import Qaj Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC Qas Qai QbR Qft QaQ QU Qaa Qac QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


 

 
Import QaQ.
Import QaDs.
Import Qb2.
 
Import Qb3S QcjP Qalw QbtU QU5 QagQ.
Import QY QbCM QaW.
Theorem Ylt4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax actual ->Ya actual(strlit "msg")message ->
evaluate(Yax,actual)=(Some(panSem.Return(ValWord frame)),final) ->
w2n cell+8<=w2n message ->YcC9 sys lower bs pl rows n bo arr cell(fun a=>a=cell) ->YOr start sys lower cell.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Ye12 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeTu input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=Yi)by exact(YN _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YLP;[exact Cs|eapply Yn;[exact Here|apply YpP]|exact(Yn _ _ _ _ _ _ Body(Yn _ _ _ _ _ _ TailAt(YpP after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros Low Preserve en z v Entry Eval Clock.
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaN _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yj after msg 24=panSem.Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Preserve after tailfin child msg te tx log buf directory floor fence first target owns Cover
(Yn _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa ltac:(destruct Ca as(hp & parts & records & zones & CD & CT & CI & CF & Bound & Regions & Reads);exists hp,parts,records,zones;exact(conj CD(conj CT(conj(proj1 CI)(conj CF(conj Bound(conj Regions(proj1 Reads))))))))cell eq_refl Low)as Keep.
assert(en=process)by exact(YblL sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(Yl mid)cell=memory process cell);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg cell Low)).
Qed.
End QdH6.

Module QdH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.

Import Qaby QpX QbuT Qau.
Theorem YhIF input ctxt s0 k b sys lower key addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
Yl sys=Yl b ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
List.In key Ytp ->FLOOKUP(globals sys)key=Some(ValWord addr) ->
exists bo arr pl rows n bs,Ya b(strlit "pl")pl /\
w2n YF<=w2n addr /\w2n addr+24<=w2n bs /\YbO b bo arr pl rows n bs addr.
Proof.
intros D start At Sys Back Time U P Member Bind.
destruct(YetQ input ctxt s0 k sys lower D Sys Time U P)
as(b' & first & bo & arr & pl & rows & n & bs & At' & FirstBody & Same & Which & J & W & Index &
hp & directory & parts & keybuf & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YfZ start b b'(proj1 M)At At')as <-.
destruct W as(Pl & B & Lo & PlEnd & Rlo & Rend & Row & Count).
destruct(Ycfw start sys key M(Yad _ _ _ D)Sys Member)
as(x & post & nib & _ & _ & _ & Above & _ & _ & Lookup & _).
rewrite Bind in Lookup;injection Lookup as <-.
destruct(YeBD input ctxt s0 k sys addr key D Sys Member Bind)as(b0 & B0 & High).
change(FLOOKUP(globals(Yl sys))(strlit "bs")=Some(ValWord b0))in B0.
rewrite Back in B0;change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord b0))in B0.
rewrite B in B0;injection B0 as <-.
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))
by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmH input ctxt s0 k first _ first D First(reached_root _ _))as(owner & Owner & Sk).
rewrite Bfirst in Owner;injection Owner as <-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0 & key0 & log & _ & tab & _ & K & _ & _ & _ & LoLog & JEnd & OEnd & _).
rewrite Sk in K;injection K as <-;lia. }
exists bo,arr,pl,rows,n,bs;split;[exact Pl|split;[exact Above|split;[exact High|]]].
apply(YyQ first b bo arr pl rows n bs addr(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows /\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell addr Above ltac:(lia))(conj Buffer KeyReg)))).
Qed.
End QdH7.

Module QbHQ.
Import QaMV Qa5r.
Import Qaxy Q5q Qax3 Qaw9 Qafj QKS QccJ Qlj Qdj Qcs.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F Q4N.
Import QapK QU.
Import QE4 QRO QlT.
Import Qga.
Import Q8w.
Import Qk7.
Import QbQ.
Import QaCh.
Import QbGD QatP.
Import Qr2 Qbur.
Import QaJM QCo QB8 Qah Qew QbM.
Import Q9R.
Import QcKl.
Import QauF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC QcP Qas QeG Qcl Qai QbR QbJ Qft QY QaQ QU QaE Qac QN QT QJ QG.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qava.
Import QbzW QaQ Qcl.
Import QaaO Q7u.
Import Qbur QuV Qa1 QaK Qoc Qh8 Qa1R.
Import QN.
Import QaDs Qft.
Import Qb2.
Import Qbz4.
Import QsV.
Import Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QG Qac QT QJ QbR.
Open Scope N_scope.
Import QaA QY Qas QbC QU QbJ QhO Qcg QfG QJ.
Import alignment.
Import Qvv Qfn Qai.
Import panLang.
Import Qvv.
Import QKU.
Import Qad.

Import QwS QAk QsV QaR.
 

Import Qyv.
Import Qvu.
Import Qrk Qai.
Import QwY.
Import list.
Import pan_commonProps.

Import Qad.
Import Qv9 QaA.
Import QU QT QJ QY.
Import QaR.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qac QJ Qad.


Import QbC QaA.
Import QG.
Import Qfn QhO Qas.
Import QsV.
Import QavT.


Import QwS QaR.
Import QqW.
Import QwY Qvv.
Import Qvu QtB QrX.
Import Qyv QY.
Import QaBI QuV Qoc QlT Q4N Qv9 Qeu.
Import Qr3.
Import QOo Qabe QbJ Qrk.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).


Import QaB QcbI QcbJ.
 
Import QaCi QbPi Qaf QUZ Qdm QbW0 QafC Qb7 Qan QG Qaa Qab.
Import Qaj Qb2R QcO Quf Qbf8 QaW.
Import QbnH Qau QacD Qb4f QbKr QbKs QtA QaT QaO QZ Qaq.
Import QcbK QB8 QbJB.
Import Qckx.
Import QbgF QOK QbO6 Qa64.
Import Qar QcbP Qoc QQ Qac.

Import QcMG QdH6 Qb9k QZd QaDs Qae QaN QcKq QdH7 QbAH QadT Qc5n Qaws Q5X QaQ QpX.

Theorem YjgS input ctxt s0 k beacon lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW beacon ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yfur start beacon lower.
Proof.
intros D start Beacon U P ls rv fin sys Entry Root Run Time bo0 key cell _ _ Member Bind Payload.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhIF input ctxt s0 k beacon sys lower key cell D Beacon Root eq_refl Cut U P Member Bind)
as(bo & arr & pl & rows & n & bs & Local & Sp & High & Prior).
assert(Cell:w2n cell+8<=w2n bs)by lia.
destruct(YgHu input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell)
as(after & tailfin & child & msg & before & mark & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address &
AF & TA & Msg & Warm & Journal & At & Child & Tail & Name & Inc & Mark & End & Clock & Target & Geo & Fit & Len & Cases).

destruct(Ycgf input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)
as(First & EntryFrame & Pair).
destruct Cases as
(launch & launched & head & endrun & ret & Visit & Call & Quiet & Active & Group & Head & Drive & E & Seed & HeadGroup & Joint & (Placed & BufHead & Place & (Aligned & RootFields) & SlotHead) & Orders & Marks & TimeH & Packets & Restore & Build).

assert(Watched:YaGP head bs pl bo cell).
{ destruct(YdBp input ctxt s0 k sys key cell driver head D Root Member Bind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head)))as(nib & Ni & Gap & Frontier).
right;split;[exact(Payload pl Local)|split;[exact Cell|split;[exact Frontier|]]].
split;[exact(YjhE input ctxt s0 k sys driver head key cell D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))Member Bind)|].
intros x X;rewrite Ni in X;injection X as <-;exact Gap. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tb:lower<=clock beacon)by(pose proof(YaH _ _ _ _ First);lia).
destruct(Y2N start beacon lower M(Yad _ _ _ D)U P Beacon Tb)
as(pre & Rpre & ToB & BeB & _).
destruct(Y3i input ctxt s0 k lower D U P pre Rpre
ltac:(pose proof(YaH _ _ _ _ ToB);lia))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(Yal8 input ctxt s0 k beacon lower bo arr pl rows n bs cell be D U P Beacon Tb Prior BeB)as Room.
pose proof(Yap5 Yk9 sys input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root)as Band.
destruct(YftR input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell(be+n2w 32)%w rv
D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room
(fun j=>Yap6 Yk9 sys j input ctxt s0 k beacon lower bo arr pl rows n bs cell be
D U P Beacon Tb Prior BeB Entry Root))as(_ & Driver & (_ & _ & _ & en & done & IncSite & Ev1 & Keep) & _).
pose proof(Driver head endrun ret(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head))
Drive cell Watched)as DriveCell.
split.
- destruct(YabL start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out & Out & Site).
pose proof HeadGroup as(h & _ & _ & _ & _ & _ & Hi & Tx & Fe & Fm & Mf & Top & _).
change(w2n Yy)with scratchStart in Hi.
apply(Ylt4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg
D Out Site U P Time Run Pair Cell At Msg Child ltac:(lia)).
pose proof(YaC9 sys bo arr pl rows n bs cell Pair)as S.
refine(YfC3 input ctxt s0 k beacon out sys lower bs pl rows n bo arr cell
D Beacon Local Out Site ltac:(rewrite Run;exact Time)S Cell Sp(ex_intro _ key(conj Member Bind))U P _).
intros ready t frame Scope Ev Call0 Cut0.
destruct(Yfno input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv ready t frame
D Beacon First EntryFrame Out Site U P Time Run S Cell Scope Ev Call0 Cut0)
as(x & y & r & SiteX & Ex & Back & _ & Words).
assert(x=head)by(exact(YVj sys x head
(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)
(Yn _ _ _ _ _ _ Scope SiteX)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Head)))).
subst x;rewrite Drive in Ex;injection Ex as _ <-.
change(memory(Yl t)cell=memory ready cell);rewrite Back.
exact(eq_trans DriveCell(Words cell ltac:(lia))).
- intros u v Here Ev.
assert(u=before)by exact(YGy sys u before
(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)Here Tail).
assert(u=en)by exact(YGy sys u en(YN _ start(proj1 M)_ _ Root)Here IncSite).
subst en;rewrite Ev in Ev1;injection Ev1 as <-.
apply Keep;right;split;[specialize(Payload pl Local);lia|split;[exact Sp|]].
intros nib Nib.
destruct(YdBp input ctxt s0 k sys key cell sys_body sys D Root Member Bind(reached_root _ _))
as(nib0 & Ni & Gap & _).
rewrite(YjS input ctxt s0 k sys sys_body sys D Root(reached_root _ _))in Ni.
rewrite Nib in Ni;injection Ni as <-;exact Gap.
Qed.
End QbHQ.

Module Qc7K.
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
Import QeD QY QbPB QbPA Qa5R Qau Qb8 QmD Qan QaK Qap QbQ Qaj QuH Qhk QawO Qaup QbY QvG QpV QQ Qab Qai QJ Qac Qag Qald Qap5 Qaa QN QdY QG Qeu Qng QaT Qaw QLy Qke Q7d QhC QU Qbr QcLu QaCR Qv7.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qys QbPA Q7d Qa3i Qeu Qng QaT Qks QAZ QcL QbQ QaE.
Import QbPB QdY.
Import QaX5 QUL Qa9X Qcb8 Qbp0 Qke.
Import Qb4B QbPz Qamg QzO Qclr Qbp1 Qa9V QaQI QaL0 QbTZ QajZ QbDK QakI Qamf QacO QbnT QbAf Qbbd.
 
Lemma YgQN input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yab a ev ->Y7 a ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
Yjr a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
forall d e,reached Yz a(Ye1 d)e ->Yl e=Yl a ->
YHD d e ev rec.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeb a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YcSk input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YcSm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix & Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(Ye1 d)e Yby en ->
forall w,reached Yby en Ygs w ->Ya3q a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
destruct(Ycph input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_ & Make).
exact(Make ca Arg Owned(Transport(Y2w a e msg Ea Init))). }
assert(Both:forall h,reached(Ye1 d)e YcN h ->tail_active h ->
forall w last v,reached YcN h Yhr w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")v),last) ->Yawb w).
{ intros h V(child & r & Stack)w last ex Sc Fault.
destruct(YaVP d e h(proj1 Me)V)as(en & AtG & Hit).
assert(Warm:forall b s,reached Yby en Ygs b ->evaluate(Ys4,b)=(None,s) ->Yaaa a s).
{ intros b s R RunW;exact(YbA5 a b s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ AtG R))
(Ready en AtG b R)RunW). }
destruct(YdHV input ctxt s0 k lower a u en h YcN D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)
as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact(Ydof input ctxt s0 k lower a u h w last actual r ex D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
}
assert(Commits:forall en branch t,reached(Ye1 d)e Yby en ->
reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
YbIj t).
{ intros en branch t V R Arms.
refine(YeLF input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms _).
intros w s Hit RunW.
exact(YbA5 a w s ev(path_mapped _ _ _ _ Me(Yn _ _ _ _ _ _ V Hit))
(Ready en V w Hit)RunW). }
assert(Forget:forall en,YIz a en ev bs tx msg fence first ->
Y3S en ev bs tx msg fence first).
{ intros en(p & rs & n0 & b & ar & lg & bu & sp & F & A & E & L & R & S & O & N & H & B0 & W & _).
exists p,rs,n0,b,ar,lg,bu,sp;repeat first[assumption | split]. }
assert(Reads:forall en w,reached(Ye1 d)e Yby en ->reached Yby en Ygs w ->
YamA w ev /\YaAw w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0 & Warm & Transport & ca & Arg & Owned).
destruct(YdPR input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Forget en(Warm Le))Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned(Transport(Y2w a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Ye1 d)e Yby en ->reached Yby en branch t ->
(branch=gc_col \/branch=YcN) ->Yb4r t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(YdHW input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yd4N w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(Ycpr t true(path_mapped _ _ _ _ Men Hit) (Commits en _ _ AtG Hit(or_introl eq_refl)))). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(YbWX w ev Mw Seed)|]].
exact(YcjV input ctxt s0 k lower a u w ev D U P Site
(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;split.
{ destruct(YaVP d e h(proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcN AtG Hit(or_intror eq_refl))(Ycpr h false(path_mapped _ _ _ _ Me AtH) (Commits en _ _ AtG Hit(or_intror eq_refl)))). }
intros w last ex ActiveTail R Iw Fault.
exact(YdAq input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))
Body Low Fr Gap(Both h AtH ActiveTail w last ex R Fault)Iw Fault). }
split;[exact Inputs|split].
- intros h AtH w last ex Act Sc Fault;exact(Both h AtH Act w last ex Sc Fault).
- exact(YelL input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
Qed.
End Qc7K.

Module QdH8.
Import Qhk.
Import QFc QdM.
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
Import QeD Qas QY QT QeJ QmD Qan QaK Qgx QbQ Qaj QaD Qte QQ QbS Qab Qai QJ Qcn Qac QbHG QcMn Qa5S Qbn1 QzO QaNA Qof Qiv QeX Qaa QN QkW QG Qaz Qv7 Qeu Qng QaT Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.

Import Qc7K Qcj QgW QcK QnA QaR QcC QcO Qb8 Qap QaV QAZ Qke Q7d QhC QU Qbr Qag.
Local Opaque evaluate guestAst Yi.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

 
Lemma YkC0 input ctxt s0 k lower(a u e t:RunState)d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yab a ev ->Y7 a ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
YZ a bs tx msg fence first owns ->Yau a ->
YeH a fl ev aa ak ->Ybf a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
YHD d e ev rec /\
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) /\
(Yce t \/
(exists w last,reached Yz a Yhr w /\evaluate(Yhr,w)=(None,last) /\Yl t=Yl last)).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target R Tables Rows Child Journal At Eq Run Flow.
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Tables bs tx Bs Ts)as(Fields & TxRows & _).
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybo;exact(f_equal panSem.Word(proj1 Child)). }
assert(Init:Yjr a msg 152).
{ intros h0 P0.
destruct(Yxf a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))
as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite A,(proj1 Child);apply Ybo|exact Ra]. }
pose proof(YgQN input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq)as Ctx.
pose proof(proj2(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq))as Sender.
refine(conj Ctx(conj Sender _)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YaNh input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low
Me Fr Gap Ctx Run Flow)as[(((St & _) & _) & _)|(_ & _ & h & z & w & last & Visit & _ & _ & _ & Sc & _ & Call & Exit)].
- left;destruct(YeK t ev rec St)as(sp & _ & L & H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))).
- right;exists w,last;exact(conj(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Sc))(conj Call Exit)).
Qed.
End QdH8.

Module Qb44.
Import QaW.
Import QaRX QrU.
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
Import QaG0 QaVl QhC QRE Q5W QVc QaYT QayA QeD QAs QbjP QaIQ QaMZ QY QT Qdd Qa2 Qb8 Qj7 QcK QcW QZ QbF Qap Qko Qbg Qcc QaE QaL Qvz QsY QQ QbS QiP QgB QyW QoL Qab Qkv QJ Qac Qag Qov QiX Qj4 QN QdY Qbh QxG Qj3 QIK Qad Qbo Qaw.
Import QakG QyV Qah.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QlO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import Qao.
Import QZd QcL Qai Qaw Qbpr Qcf QdX QaE QbK QbF Qap QZ Qac QlK Qah QmT QcO QaQ Qau Qaa QY.
Import QmS QMG Qbrn Qqp QKo QkT QcK QbA Qam.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YgAT input ctxt s0 k lower head last child rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)head ->
mapped head -> Ya0 head child rec -> YG child -> w2n rec+104<=w2n child ->
scratchStart<=w2n rec ->Yj head child 112=panSem.Word msg ->YxK head child rec msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->
Ya0 last child rec.
Proof.
intros D start Init Root M(Ev & Cur & Em & Placed)Fr Gap Lo Ptr Mode U P Time Run.
destruct(Ybh9 input ctxt s0 k lower head last child rec ret msg D Init Root Em Ev Cur Fr Gap Lo Ptr Mode U P Time Run)as(A & C & _ & Keep).
refine(conj A(conj C(conj(YsF _ head last _ _ Em Run)_))).
apply(YaC0 head last child Placed).
+ intros a Field.
destruct(Yaoa child rec a Fr Gap Field)as(Away & High).
refine(Keep a ltac:(lia) (or_intror High)_ Away).
destruct Field as(i & Off & Eq);left;right;exists i;split;[|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+ destruct Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
destruct child_start_cap as(Ex & Live & CapSafe).
assert(CapInit:YdS(w2n child)(globals head))by(exists fp,top;auto).
destruct(YXc _ head last _ _(proj1 M)Ex Live CapSafe CapInit Run Logic.I)
as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YVV=Some(ValWord f))in Fptr.
rewrite(Yaze(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YVV in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
exists fp,sp;intuition lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkD4 input ctxt s0 k lower(s t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Ybm s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Ybm,s))) ->
mapped s ->Y7 s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->Yn5 s ev rec ->YbKd false s t ev rec ->
Yzd s ->
Yce t.
Proof.
intros D start Init Root U Pairs Time Ms Ga Fr0 Gap0((Ev & Old & Emp0 & _) & _)Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len)Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(Ya6T Ybm s site last msg _(proj1 Ms)Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbK hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply YLw;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbK;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YFz en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
assert(Em:Ybd en)by(unfold Ybd;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:YpE en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y3q en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(YP _ _ _ _ Open Me)as Mo.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ya8B Ybm s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y09 en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(YRU en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite Yq in H by lia;lia. }
pose proof(Ya6M en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YxK entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(Ybhn s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(YagO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(At:reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)entry)
by exact(Yn _ _ _ _ _ _ Root LocalStart).
assert(Ready:Ya0 entry child cr).
{ refine(conj Ev'(conj Cur'(conj _ _))).
- exact(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D At(or_introl eq_refl)).
- apply(YaC0 opened entry child Placed).
+ intros a(i & I & ->);apply Above.
destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+ destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite Gentry;exists f,top;auto. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ LocalStart))as CutTime.
rewrite Body in CutTime;cbn[snd]in CutTime.
exists child,cr;refine(conj Fr(conj Bottom(conj Gap _))).
exact(YhF final t child cr Final
(YgAT input ctxt s0 k lower entry final child cr out msg D Init At Men Ready Fr Gap Bottom Ptr Q U Pairs CutTime Body)).
Qed.
End Qb44.

Module Qcmb.
Import QU.
Import QaW.
Import QaRX QrU.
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
Import QaG0 QaVl QhC QRE Q5W QVc QaYT QayA QeD QAs QbjP QaIQ QaMZ QY QT Qdd Qa2 Qb8 Qj7 QcK QcW QZ QbF Qap Qko Qbg Qcc QaE QaL Qvz QsY QQ QbS QiP QgB QyW QoL Qab Qkv QJ Qac Qag Qov QiX Qj4 QN QdY Qbh QxG Qj3 QIK Qad Qbo Qaw.
Import QakG QyV Qah.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QlO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QjC Qcp QT Qdd QcA Qax Qiq QbO QiB Qbi Qj5 QcS QQ Qdc Qat Qf9 QdW Qaf QJ QN QlF QLN QG Qjv Qae.

Open Scope N_scope.

Import Qao.
Import QZd QcL Qai Qaw Qbpr Qcf QdX QaE QbK QbF Qap QZ Qac QlK Qah QmT QcO QaQ Qau Qaa QY.
Import QmS QMG Qbrn Qqp QKo QkT QcK QbA Qam.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:
excludes_site YB3 neutral(Yh guestFn_frame_start)=true /\
check_live false(Yh guestFn_frame_start)=true /\YpF(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QcK QMG QoL Qmh QcW Qcf Qb44.
Lemma YfK8 {F}(op opened entry:state 64 F)ev rec m child cr:
mapped op ->Y7 op ->Ybd op ->
YD op ev ->FLOOKUP(globals op)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->Ya op(strlit "msg")m ->Ya op(strlit "kind")(n2w 2) ->
evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->YD entry child ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YHY cr a ->memory entry a=memory opened a) ->
YG child ->Ybd entry ->Ya0 entry child cr.
Proof.
intros M Arena Em Ev Prev Top Room Msg Kind Run G Act Cur Other Fr Empty.
pose proof Arena as(hp & fp & top & (_ & Fe & Se) & _ & _ & _ & Low & _).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord top))in Se.
rewrite Top in Se;injection Se as <-.
pose proof(YFz op opened ev m fp m _ _ M Ev Msg Fe Top Low(or_intror(N.le_refl _))Room(Ybo op m 120)Run)as CodeRoom.
pose proof(YFR op opened _ M Arena Run Logic.I)as Post.
destruct(YSh op opened ev(n2w 2)m fp m _ _ M Em Ev(ex_intro _ rec Prev)Kind Msg Fe Top Low
(or_intror(N.le_refl _))Room(Ybo op m 120)CodeRoom Run Post)
as(cc & cr0 & [= <-] & _ & Cur0 & Bottom & Gap & Placed & _).
pose proof Cur as C;rewrite G,Cur0 in C;injection C as <-.
refine(conj Act(conj Cur(conj Empty _))).
apply(YaC0 opened entry child Placed).
- intros a Field;apply Other.
destruct(Yaoa child cr0 a Fr Gap Field)as(_ & Bound).
intros(i & L & Eq);subst a.
pose proof(w2n_lt child);rewrite Yq in Bound by lia;lia.
- destruct Placed as(base & height & cap & f & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & Bot & Fits & Max).
rewrite G;exists f,top;auto.
Qed.
End Qcmb.

Module Qbn2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qni.
Import QaA Qf8 Qbx Qht QbM Qas QdU Qah QbSF QdI QdJ QaK Qba Qawa QGB QdL QQ Qab QcO QJ Qub QcU QakC QpP QOr Qbf QaG QN Qaq QG Qaz Qby QeY Qad Qahp QcC.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

 
Theorem YbNR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
let Live:=fun u=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u in
Live s ->Live t.
Proof.
intros M Gl Dom Byte W Sub End(_ & _ & _ & TxEnd & Low)Live(Reg & Links).
assert(Keys:forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros;now rewrite Gl).
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
split.
2:{ refine(YMx s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)
G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,YcS s hp owns items ->
forall a,YhQ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r & b & len & R & Seg & C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yat9 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YS in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(Ycu s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YyX s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(YmL _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(Yc1 s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.
End Qbn2.

Module QcwZ.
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
Import QaA QaV2 QaNl Qbb QON QarE Qcq QY QT QU Qqa Qoi QQ QbW Qar2 Qmy QF6 Qayq Qbf QaG QaR QN Qaq Qar Ql2 QaO Qsz Qad Qa4 Qbm QaT Qcd.
Open Scope N_scope.

Local Abbreviation setter := (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.


Import QaCK QbM Qew Qah QdL Qgp Qa5W QmO QaOL QcU QakC QcC.

 
Theorem YdRa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)r hp key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yau s ->YeO dir(w2n arr+128) (w2n tx)owns s ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->YbA1 r hp key ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau t /\YeO dir(w2n arr+128) (w2n tx)owns t.
Proof.
intros BsOwn TxOwn FenceOwn M(Group & Catalog)Links Covered Slot Row H Q ArgD Key Val Run.
destruct(YaSE s t bs tx msg fence first r hp key value ret owns BsOwn TxOwn FenceOwn
M Group Slot Row H Q ArgD Key Val Run)as(Post & W & _ & top & Pt & Grow).
pose proof Group as(h0 & old & fresh & warm & L).
change(YFq s bs tx msg fence first h0 old fresh warm owns)in L.
pose proof L as(Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
pose proof(Yc7 s hp h0 H Ptr)as E;subst h0.
destruct(Yden s msg r Slot)as(spec & Member & AtSlot).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya6 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YA in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yv r<>Yv q)by(intro Bad;exact(YadE(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(YjU s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run b len a
Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell). }
pose proof(YA5 s t ret M Run)as Names.
assert(Account:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ refine(Yao(strlit "bal_accounts")YgW _(setter,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
pose proof(Names(Yae false)ltac:(cbn;tauto))as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Covered as(h & parts & records & zones & ix & P & Frozen & Areas).
pose proof(Yc7 s hp h H P)as Eq;subst h.
split;[split;[exact Post|]|split].
- refine(YbrU s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix
M Catalog L Cold Pt Grow Account Name Dom Byte Frozen _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
- exact(Ya7e s t bs tx msg fence first hp top old fresh warm owns L Cold Pt Grow
(eq_trans(Names _(or_introl eq_refl))Bs)(eq_trans(Names _(or_intror(or_introl eq_refl)))Ts)Dom Byte Links).
- refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp top parts records zones ix
Covered Frozen M H Pt Grow Dom Byte Account Name _).
intros b len Pick a C;exact(W b len a(proj1(Areas b len Pick))C).
Qed.
End QcwZ.

Module Qbe6.
Import asm.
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
Import Qnr QaA QaB QjY Qasz QbOE QaCK Qas QY QT QX0 QU QE7 QcK QZ Qap QaE QQ QbS QOR Qbq Qac QbA Qh5 Qbs QnA QaR QN Qaq Qar QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Import QcwZ QcU QmO Qic QgD QcC.
Section Warm.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let Active:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)owns s.

Lemma warm_frame s t:Yl t=Yl s ->Active s ->Active t.
Proof.
intros Same(Reg & Links & Read).
exact(conj(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Reg)
(conj(Yb8 s t Same Links)(Ym8 _ _ _ _ s t Same Read))).
Qed.

Lemma YgQE(s t:state 64 F)ev r hp addr ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->w2n Yy<=w2n addr ->w2n addr+Yas r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(warm_frame fin t(eq_trans EndFrame Inner)).
pose proof(warm_frame s en eq_refl Init)as(Reg & Links & Read0).
exact(YdRa en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
r hp addr(n2w 1)rv BsR TxR MsgR Men Reg Links Read0(or_introl S152)
(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp(or_introl(or_intror(conj High Fit)))
eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma YkCH(s t:state 64 F)ev r hp addr c ret:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->w2n Yy<=w2n addr ->w2n addr+Yas r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Active s ->Active t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(warm_frame u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(warm_frame fin u Inner).
exact(YgQE en fin ev r hp addr rv Fr M Ev S168(Yhs s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(warm_frame s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma Ycyw(s t o:state 64 F)root stack ev rec tail l(builder:Qas.builder_region)a b c ck:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Active s ->Active t.
Proof.
intros M Original Name C0 E BsR TxR MsgR Init.
pose proof Original as(N & Ix & LF & LH);pose proof Name as Addr;pose proof C0 as C.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(warm_frame z t Ft).
exact(YkCH en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR(warm_frame s en eq_refl Init)).
Qed.
End Warm.
End Qbe6.

Module Qc7L.
Import QON.
Import Qah Ql2 Qmk Qew.
Import QbM.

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
Import QaA Qf8 QayB Qb9 QaAD QaIr QaA7 Qaqw QaCK QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qap QaiY Qij QaV Qnf QD8 Qj9 Qsb QaTW QdN QQ Qa6 Qgr Qbc QeV Qat QXX Qv3 Qab QaC Qd7 Qao QJ Qac QcbY QbA Qh5 QaG QmP QaR QN Qaq Qar Qa3 QBl Qaz Qby QDy QaO Qad Qav Qae.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Import Qbn2 QcwZ Qbe6 QaJp QmO QcU QcC QdI Qas QgD.
Lemma YgRn {F}(c t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws dir floor packet bytes(owns sel:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
216<=w2n bs ->mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall x len,YR bs pl rows n bo arr tx log builder fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(forall p len,sel p len ->owns p len) ->
let Active:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
Yau s /\YeO dir(w2n arr+128) (w2n tx)sel s in
Active c ->Active t.
Proof.
intros builder Floor M Fr Ev Sk Car Links Order Rx Run Sub Early Journal Incl Active(Rc & Lc & Reads).
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yv b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply active_key_region).
assert(Q:YbA1 b hp(YE bs)).
{ right;refine(YazE hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_ & _ & _ & _ & TF & FM & _).
pose proof(proj2 Order)as BT.
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Ie:Active e).
{ destruct(YbNR c e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Journal(conj Rc Lc))as(R & L).
refine(conj R(conj L(YLf dir tx(w2n arr+128)sel c e M Reads _ D1 B1 _ _ _))).
- intros h H;exists h;split;[exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))G1)H)|lia].
- exact(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))G1).
- exact(f_equal(fun g=>FLOOKUP g(Yae false))G1).
- intros p len O Lo Hi x(Lx & _);apply U1;right;lia. }
destruct Ie as(Re0 & Le & Read).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(YdRa e u2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns b hp _ _ v2
BsO TxO FenceO Me Re0 Le(YMX e dir _ _ sel owns Incl Read) (or_intror Field)Tb2 Hp Q T K V Run2)as(Ru & Lu & Cu).
destruct(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u2 _ Final(conj Ru(conj Lu Cu)))as(Rf & Lf & _).
refine(conj Rf(conj Lf(Ym8 _ _ _ _ u2 _ Final _))).
destruct(YaSE e u2 bs tx msg fence first b hp _ _ v2 owns BsO TxO FenceO Me(proj1 Re0)
(or_intror Field)Tb2 Hp Q T K V Run2)as(_ & Words & _ & top & Pt & Grow).
pose proof(YA5 e u2 v2 Me Run2)as Names.
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel e u2 Me Read _ Dom Byte _(Names(Yae false)ltac:(cbn;tauto))_).
- intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-;exists top;auto.
- refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_htab_set,e)(proj1 Me)_ _ _ Run2);vm_compute;reflexivity.
- intros p len O _ _ x Cell;exact(Words p len x(Incl p len O)Cell).
Qed.
End Qc7L.

Module QaCS.
Import QaA QgD Qas QZ Qac Qub QY Q0G QsC QnF QclR.
Import QxD.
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
Import Qf8 QbL Qbe QaB QCE QaGd Qa6V QaQ8 QbC5 QdP Qas QT QU Qro Qdl QGT Qqa Qt5 Qp7 QlZ Qij QaD QQ Qa6 Qbc Qat Qab QDh Qh7 Qaf Qao Qbwu QJ QfY QbHC QdM Qaa QaG QN Qa3 QG Qaz Qby QDy Qad Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.


Import list.
Import alist.




Import QY7 Q0U QdI QcU Qic QcC Qdp Qf8 QbT QaO QaT QbC Qaq.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.

Lemma YsO(s t:state 64 F):Yl t=Yl s ->G s ->G t.
Proof.
intros Same(R & W);split;[exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Yb8 s t Same W)].
Qed.

Lemma Yd2C(s:state 64 F):G s ->Yb5 52 owns(YE bs).
Proof.
intros(R & _).
set(key:=YE bs).
assert(Own:owns key 64)by(apply Cover;left;left;apply Qf8.active_key_region).
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B).
destruct(B key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
split;[exact Fit|].
assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YA;rewrite(Ynn key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.

Theorem YgRk(start u t:state 64 F)f rest ret:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
Ya u(strlit "k")(YE bs) ->Ybt u log ->G u ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site M At Kind Key Names Gu Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.

pose proof(proj1(proj1 Gu))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
destruct(YsO u en eq_refl Gu)as(Reg & Links).
apply(YsO z(empty_locals(set_locals(locals u)z))eq_refl).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
set(spec:=Build_record_table 64 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(vm_compute;intuition discriminate).
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
destruct(YaQa en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)val v
(path_mapped _ _ _ _ M Visit)Cover Names Bounds Member(N.le_refl _)Slot Mut(Yd2C u Gu)
T K V Reg Body Links)as(R & W & _);exact(conj R W).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
destruct(Ycvt en z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab(YE bs)v
(path_mapped _ _ _ _ M Visit)Cover Names Bounds Room Member Mut Slot T K Reg Body Links)as(R & W & _);exact(conj R W).
Qed.
End Driver.
End QaCS.

Module Qcmc.
Import QaA QgD Qas QZ Qac Qub QY Q0G QAv Qbo QaCS.
Import QxD.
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
Import Qf8 QbL Qbe QaB QCE QaGd Qa6V QaQ8 QbC5 QdP Qas QT QU Qro Qdl QGT Qqa Qt5 Qp7 QlZ Qij QaD QQ Qa6 Qbc Qat Qab QDh Qh7 Qaf Qao Qbwu QJ QfY QbHC QdM Qaa QaG QN Qa3 QG Qaz Qby QDy Qad Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.


Import list.
Import alist.




Import QY7 Q0U QdI QcU Qic QcC Qdp Qf8 QbT QaO QaT QbC Qaq.
Import alignment.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.


Theorem YkEU(start e t:state 64 F)ret:
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->Ybt e log ->G e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M0 At(Early & After)KeyGap Sk So Names0 Init Run.
pose proof(proj1(proj1 Init))as R.
pose proof Bounds as(_ & JB & BA & AT & _).
pose proof(path_mapped _ _ _ _ M0 At)as M.

pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }

assert(Own:owns(YE bs)64)by(apply Cover;left;left;apply Qf8.active_key_region).
assert(Gx:globals x2=globals e)by exact(eq_trans G2 G1).
assert(N2:Ybt x2 log)by(unfold Ybt;rewrite Gx;exact Names0).
assert(ScratchRoom:w2n(YE bs)+52<=w2n arr+128)by lia.
assert(R2:G x2).
{ split.
- exact(Yb8x e x2 bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
(YE bs)52 M(proj1 Init) (or_intror(conj eq_refl(conj eq_refl ScratchRoom)))Early ltac:(lia)Own
Gx(eq_trans Dom2 D1) (eq_trans B2 B1)W).
- refine(YMx e x2 bs tx msg fence first h h owns(YE bs)64 0 R Hp
ltac:(unfold Yo;rewrite Gx;exact Hp) (N.le_refl _) (or_intror(conj Early After)) (or_introl Own)
_ _(eq_trans Dom2 D1) (eq_trans B2 B1) (N.le_0_l _) (or_introl eq_refl)_(proj2 Init)).
+ now rewrite Gx.
+ now rewrite Gx.
+ intros a _ _ Away;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with |-G ?last=>apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t2 last eq_refl)end.
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(YgRk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x2 t2(strlit "jdel") []ret
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)K2 N2 R2 Ey).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & AllocRoom & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(AllocRoom Hi);change(w2n(n2w 32:word 64))with 32 in AllocRoom.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(top:=Yaa h(n2w 32))in *.
assert(G5all:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord top))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(Step:table_heap_frame x2 x5 h top).
{ constructor.
- unfold Yo;rewrite Gx;exact Hp.
- unfold Yo;rewrite G5all,FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold top,Yaa;apply aligned_align.
- lia.
- apply RestG;discriminate.
- apply RestG;discriminate.
- exact(eq_trans D5 D4').
- exact(eq_trans B5 B4).
- exact Keep. }
assert(R5:G x5).
{ split.
- refine(YgJ x2 x5 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes h top
(path_mapped _ _ _ _ M(Yac _ _ _ _ L2)) (proj1 R2) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Step _ _);
apply RestG;discriminate.
- exact(YsY x2 x5 bs tx msg fence first owns h top(proj1(proj1 R2))Step(proj2 R2)). }
assert(N5:Ybt x5 log).
{ unfold Ybt;rewrite !RestG by discriminate;exact N2. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
lazymatch goal with |-_ /\Yau ?last=>apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns t4 last eq_refl)end.
exact(YgRk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start x5 t4(strlit "jset") [Var Local(strlit "v")]ret
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)K5 N5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Driver.
End Qcmc.

Module QccK.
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
Import QaA Qf8 QayB Qb9 QaAD QaIr QaA7 Qaqw QaCK QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qap QaiY Qij QaV Qnf QD8 Qj9 Qsb QaTW QdN QQ Qa6 Qgr Qbc QeV Qat QXX Qv3 Qab QaC Qd7 Qao QJ Qac QcbY QbA Qh5 QaG QmP QaR QN Qaq Qar Qa3 QBl Qaz Qby QDy QaO Qad Qav Qae.
Import QxD.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Import Qbn2 Qc7L QmO QaJp QbM.
Import QaCS Qcmc QcU QcC QdI QbC QnF Qub Qa6N QfR QFB QEK QaG Qac.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.


Variable sel:word 64->N->Prop.
Hypothesis Incl:forall b len,sel b len ->owns b len.
Let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=F).

Theorem YkDM(h x z:state 64 F)ev rec kb a b site f args body ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YawD f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n(YE bs)+64<=w2n arr+128 ->
f<>strlit "get_storage" ->qbb h ev rec x ->G x ->Read x ->G z /\Read z.
Proof.
intros builder M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Early OtherFn Bank Rx ReadX.
pose proof Bounds as(Before & JB & BA & AT & AF).
assert(Sub:forall p len,YR bs pl rows n bo arr tx log builder fence first p len ->owns p len)
by(intros p len O;apply Cover;now left).
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first)
by(exact(Yd8 x bs tx msg fence first _ owns(proj1(proj1 Rx))Sub)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Above:globals z=globals x ->
(forall p,w2n arr+128<=w2n p ->memory z p=memory x p) ->Read z).
{ intros Gl Words;refine(YLf dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yo;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly & _);apply Words;lia. }
pose proof RM as(hp & old & fresh & warm & Ptr & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof Order as(Lo & Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
unfold YawD in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywn guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(Gl & W).
split;[|apply Above;[exact Gl|intros p LoP;apply W;right;lia]].
rename W into Words;rename KB into Kgap.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0 & os & fs & warm0 & H & Al & Max & BL & TL & MF0 & Fst & Limit & _).
split.
* refine(Yc45 x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs)
(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
* assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YMx x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs)
(proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yo;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
- apply bool_decide_spec in Other.
assert(Quiet:Yeu f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Other as[->|[->| ->]].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(Gl & _ & _ & _ & W & _).
split;[exact(YbNR x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mx Gl D B W Sub Early Bounds Rx)|].
apply Above;[exact Gl|intros p Low;apply W;right;lia].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
set(c:=set_locals ls(dec_clock x)).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x c eq_refl Rx)as Rc.
destruct(YgRn c z bs pl rows n bo arr tx log buf msg fence first ev fl a' b' v ws dir floor packet bytes owns sel
ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yh5 x c fl ev a' b' eq_refl Car)L
Order(Yhy x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body Sub Early Bounds Incl
(conj(proj1 Rc)(conj(proj2 Rc)(Ym8 _ _ _ _ x c eq_refl ReadX))))as(R & LinksZ & ReadZ).
exact(conj(conj R LinksZ)ReadZ).
+ contradiction.
Qed.
End Driver.
End QccK.

Module QaEM.
Import Qew.
Import Qas QTD Qajh QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qig QaiZ Q8M Qom QY Qah QhS QZ Qap Qxp QaD QaV QQ QjM Qv3 Qao QJ QKD Qsh QN QdO QG Qad Qam Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qni QnF QbZg QccK QaCS QaJp QmO Qas QcU QcC QdI QbC Qad Qae Qac Qaq.

Import Qbn2 Qa6N Qub QPb.
Import QaeV QbM.
Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun u:S=>Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u.
Let Read:=YeO dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory).
Definition YCS(x:S):=G x /\Read x.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma YaQA(x y:S):mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->
YCS x ->YCS y.
Proof.
intros Mx D B Keys W(Rx & C).
pose proof(proj1(proj1 Rx))as(hp & os & fs & wm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split;[exact(YadO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp
Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
refine(YLf dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_ & Eq);apply W;lia.
Qed.


Lemma YaDg x y:mapped x ->Yk5 x y ->YCS x ->YCS y.
Proof.
intros M(Gl & D & B & W);exact(YaQA x y M D B ltac:(intros;now rewrite Gl)W).
Qed.

Context(cacheTag:Ygv).
Lemma YeY1(start x t h:S)ev rec ws kb X site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t /\(YCS x ->YCS t).
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R & Sx & Bank & Cell) & Layout & High) & Bf & Ba) & Rx).
split.
- exact(YhRK cacheTag start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After(conj(conj(conj(conj R(conj Sx(conj Bank Cell)))(conj Layout High))(conj Bf Ba))Rx)).
-
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(YaQA x t M Dom Be _ Low).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
+ exact(K key A).
+ refine(Yao(strlit "bal_accounts")YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(YcX,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Quiet.
End QaEM.

Module QdH9.
Import Qa9x Qa9y QaLh.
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
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qalu QhX.
Import QaCk Qajd Qcd Qac0.
Theorem YkEQ(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Y6k s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp /\Yv row=dst /\YaM t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yc3k s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yc3j s dst key hp item Supported H ltac:(congruence)RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YeWt s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yb31 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+ change(memory s(tx+n2w i)%w=Word(Yv item))in Same;congruence.
+ unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.
End QdH9.

Module QdIa.
Import Qh5.
Import QhC QeD Qb9 QX0.
Import QgD QdH9 QW1 QbKl Qa9y Qnl Qub QaNm QcC.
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
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YkuT {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->(YcL bs key \/Yb4 s bs tx msg fence first key) ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yau s ->reg t /\Yau t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof Ptr as H.
destruct(YyG entry s tx(proj1 M)At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(Yx3 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YWF commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(L:Yau en).
{ refine(YMx s en bs tx msg fence first h top owns log YH 0(proj1 R)H Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Entries:Yb1 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/owns b len).
refine(Yd4 en bs tx msg fence first both extra(fun b len I=>or_introl I)_).
exact(YU5 s en bs tx msg fence first h top both log
(Yp6 s bs tx msg fence first extra owns Rt(proj1 R))H Top Al Span Before After(or_intror Jown)
(Nm _(or_introl eq_refl))(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write). }
assert(Qen:(YcL bs key \/Yb4 en bs tx msg fence first key)).
{ destruct Q as[Sep|New];[now left|right;exact(Yb2 s en _ _ _ _ _ _ Entries New)]. }
assert(Query:Y6k en tab key).
{ pose proof(proj1 Ren)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Te & _).
destruct(proj1(proj2(L bs tx Bs Te))YvT Member)as(hr & r & Pr & Sr & Tr).
change(Yj en tx 16=Word(Yv r))in Sr.
assert(A:Yv r=tab)by congruence.
exists hr,r;exact(conj Pr(conj A(conj Tr(account_query en bs tx msg fence first owns tab hr r key
(proj1 Ren)(proj1(L bs tx Bs Te))Qen Field Pr A Tr)))). }
destruct(YkEQ false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YvT tab key val v owns
Base Me Ren Member ltac:(cbn;tauto || intuition discriminate)Query Field T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
apply(Yb8 fin t End).
exact(YaCZ en fin bs tx msg fence first owns false YvT tab key val v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq)Member Field Me T K V(or_introl Query)Exec).
Qed.
End QdIa.

Module QcMH.
Import QdIa QccC QaVp Qnl QG Qaa.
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
Import alignment.
Import panLang.
Import QaA QgD Qas QT QDp QCT QU QdI QbC QQ Qab Qdp QJ QaW QAv QY7 QcU Qic QWd QIr Qad Qbo QaT QAy QcC.
Import Qaq Qac.
Import Qbpt Qbwv QaR Qh5 Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YfO4 input ctxt s0 k en t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)commit en ->
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->(Yb5 20 owns key \/YcL bs key) ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbH bs tx log bo arr floor ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D Root base reg Map Key Q Base Room(J & Cap)Geo Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s=>reg s /\Yau s).
refine(Y1w en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R & W);split;[exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yb8 s z E W).
- intros s z Ms Data Dom Byte(R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }

split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R & W).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(YyG en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(Yx3 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct Q as[Q|Sep].
2:{ destruct Geo as(Lo & Hi & Arr & Tx & Floor).
exact(YkuT en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map At Key(or_introl Sep)Base R Lo ltac:(lia)ltac:(lia)ltac:(lia) (proj1 Names)(proj2 Names)Eval W). }
destruct(YaQa u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YVG tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YVG;cbn[List.In];tauto)
ltac:(unfold YVG;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
exact(conj Rt L).
+ pose proof(Ym2 en u commit clear_storage(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
pose proof(proj1 R)as(h & _ & _ & _ & _ & _ & _ & Gap & _ & _ & _ & _ & Bs & Ts & _).
destruct(YbWc input ctxt s0 k u clear_storage u bs tx log D
(Yn _ _ _ _ _ _ Root At)(reached_root _ _)Bs Ts(proj1 Names)Gap)as(Buf & End).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
exact(proj1(history_clear_word u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value
(path_mapped _ _ _ _ Map At)Base Room Names Geo Buf ltac:(lia)
Yy(or_intror(N.le_refl _))R Eval ltac:(lia)W)).
Qed.
End QcMH.

Module QccL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q9P Qcp Q7V QMe Qd1 Qbv Qbe Qcv Qag Qac Qaa QJ Qao QaW Qbr QaV QhN QQ QG Qaf Qab Qbo Qad QcU QaR QbM QU QN QT Qat Qae QQP Qajc Qvc QFo Qd7 Qam Qa2 Qah ProtectedGlobal QtS Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QY4.

 
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Theorem YeWy(root:prog 64)
(Checked:YeM Yk6(phrase_tree_check YRs Y5j 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s /\
exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->Q call ->Q z /\registered z /\forall a,watch a ->memory z a=memory call a) ->
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a) ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time Witness Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y5j f=true ->reached root entry site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe & Reg & W).
unfold Y5j in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)as(Obs & R & K).
split;[exact Obs|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbQ root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(Y3g(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top & Top & Grow).
destruct(Y3f call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbD k _(Ybw k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YgJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YRs q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
YaU r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe & Reg & W);apply Y2B in Match;subst q.
destruct(Y4L x z r(YN _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:YdX root entry P root).
{ apply(YZN root entry P Yk6(phrase_tree_check YRs Y5j 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(Ydf no_reads YgZ p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbQ root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YaGc root entry P lower YRs Y5j M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
End Registration.
End QccL.

Module QccM.
Import QcU QhX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb3g Qa9x QaUw Qbh6 QaJM Qbb QON QbM Qas QjO Qd2 QlH QVJ Qcq QY QT Qa2 QU QbC QZ Qb5 QQ QuG Qa9 Qbn QbW QmF QaG Qaq Qar Qfv QaO Qad Qa4 Qbm QaT Qcb.
Import Qa5t.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem YbNS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->Ybr s bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) ->
YagF s bs tx dst ->YaLm s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Ybr t bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime & Cat)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YaIs s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Packet & IndexGap).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
- destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ye9B s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yhpt s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Ygm4 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem)
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
destruct Packet as((p & size & Cover & L & R) & Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
Qed.
End QccM.

Module QbZs.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.

 
Lemma Yg2v {F}(s:state 64 F)bs tx msg fence first owns dst key:
YZ s bs tx msg fence first owns ->Yau s ->
(Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->
w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
Y6k s dst key.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Links Slots Hi Fit.
destruct(Links bs tx Bs Ts)as(_ & Fields & hb & br & Pb & Sb & Rb & Wb).
destruct Slots as[T|B].
- set(spec:=Build_record_table 8 20 24 32).
assert(I:List.In spec tx_rows)by(left;reflexivity).
destruct(Fields spec I)as(h & q & P & S & Tr).
change(Yj s tx 8=Word(Yv q))in S.
rewrite S in T;injection T as <-.
destruct(Ybg s tx tx_rows fresh spec Tx I)as(pre & r & post & Eq & (_ & Field) & Width & _).
change(Yj s tx 8=Word(Yv r))in Field.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya6 s hp h r q(proj1(proj1 Gr r In))(proj1 Tr));congruence).
subst r;exists h,q;split;[exact P|split;[reflexivity|split;[exact Tr|left;split;[exact Hi|now rewrite Width]]]].
- rewrite(proj2 Sb)in B;injection B as <-.
exists hb,br;split;[exact Pb|split;[reflexivity|split;[exact Rb|left;split;[exact Hi|now rewrite Wb]]]].
Qed.

Theorem YgiY {F} deploy(Source:YTd deploy)(en:state 64 F)lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:
mapped en ->(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")arg ->
(forall(call:state 64 F)dst,YZ call bs tx msg fence first owns ->Yau call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y6k call dst arg) ->
forall site args x body ls rt r z,
reached deploy en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau call ->Yau z /\
Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qaq.YA b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YaJJ deploy en call Source(proj1 M)Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(Y5f deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+ exact(YaCZ call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)
dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)
Slot Mx Dst Key Val(or_introl Q)Ev).
+ refine(YbNS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live _(YaaE call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(Y5f deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+ exact(YaCZ call z bs tx msg fence first owns true YaC
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val(or_introl Q)Ev).
+ exact(YbNS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live(or_introl Slot) (YaaE call owns dst arg Q)Dst Key Val Ev).
Qed.
End QbZs.

Module Qa5Z.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Section ReadLinks.
Variable deploy:prog 64.

Theorem YdD1(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yau call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y6k call dst key) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YeWy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QavA.pre_getter_checked])Yau mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(YaJh s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(YgiY deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(Yc1C child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.

Theorem Yg2G(Choice:YTd deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Hi Fit Init Links.
refine(YdD1 Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key _ Init Links).
intros call dst R L S;exact(Yg2v call bs tx msg fence first owns dst key R L S Hi Fit).
Qed.
End ReadLinks.
End Qa5Z.

Module Qbl9.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.


Import QP7 QJ3 QbZs Qhk Qaz Qnl QfR.

 
Lemma Yc8Y {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first dst key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yau s ->w2n(YE bs)+59<=w2n tx ->
(Yj s tx 8=Word dst \/Yj s bs 72=Word dst) ->
YcL bs key ->Y6k s dst key.
Proof.
intros R Links Gap Slot Sep.
assert(Key:YdQ s bs tx key).
{ destruct Sep as[Low|Hi];[|now left].
exact(Yog s bs pl rows n bo arr tx log builder msg fence first key
(Yu5 s bs pl rows n bo arr tx log builder msg fence first R Links Gap)Low). }
destruct Key as[(Hi & Fit)|((h & a & H & A & Ra & _ & Ka) & (k & b & K & B & Rb & _ & Kb))].
- exact(Yg2v s bs tx msg fence first _ dst key R Links Slot Hi Fit).
- destruct R as(hp & os & fs & ws & P & Al & _).
unfold Yo in H,K;rewrite P in H,K;injection H as <-;injection K as <-.
destruct Slot as[T|T].
+ exists hp,a;split;[exact P|split;[pose proof(proj2 A);congruence|]].
exact(conj Ra(Ya7R true s hp a key Ra Al Ka)).
+ exists hp,b;split;[exact P|split;[pose proof(proj2 B);congruence|]].
exact(conj Rb(Ya7R true s hp b key Rb Al Kb)).
Qed.
End Qbl9.

Module QYy.
Import QU.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qkh Qas QT QdI QbC Qan QaK Qaj QQ Qab Qai QcO QJ QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qaa QN Qih QG Qaz QdZ QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QhC Qb9 QfR QbT Qdp Qaq QVf QUl QcU QaR QcC.
Import alignment.

Lemma YbpS {F}(s:state 64 F)bs tx msg fence first addr owns:
YZ s bs tx msg fence first owns ->owns addr 24 ->
aligned 3 addr ->Yb5 20 owns addr.
Proof.
intros(hp & os & fs & wm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)Own Al.
destruct(Bounds addr 24 Own)as(_ & _ & Hi).
assert(Fit:w2n addr+20<=dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Fit|].
apply aligned_iff in Al;change(w2n addr mod 8=0)in Al.
intros a(j & J & ->);exists addr,24;split;[exact Own|].
unfold YA;rewrite(Ynn addr 20 j Fit J).
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n addr+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n addr+j)8 ltac:(discriminate));lia.
Qed.

 
Theorem YekF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->
evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

Ya en(strlit "addr")key ->Yb4 en bs tx msg fence first key ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(Al & _ & X & RX & Address) (Reg & Cat)Links.
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X Reg RX)as Both.
pose proof(YbpS en bs tx msg fence first key wide Both(or_intror Address)Al)as Query.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(B:wide bs 80)by(left;apply Included;left;left;left;left;auto).
assert(T:wide tx 72)by(left;apply Included;left;left;right;auto).
destruct(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R)) (ex_intro _ key(conj Arg Query))
(Y8t _(or_intror(or_introl eq_refl))en lower bs tx msg fence first wide key
(path_mapped _ _ _ _ M Root)B T Arg Query) (conj Both Cat)Links)as((Rt & Ct) & Lt).
exact(conj(conj(Yd8 mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End QYy.

Module Qbn3.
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
Import QaA QgD QbM Qas QY QT QDp QCT QU QRV QbC QZ QaD QQ Qab Qdp QJ Qub QaNm QcU QabZ Qie Qad QaT QcC.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem Yj7w {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Yau s ->Yau t.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap Run Links.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).

destruct(YyG entry s tx(proj1 M)At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(Yx3 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YWF commit entry s t h log tab key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
apply(Yb8 fin t End).
refine(YbLY en fin bs tx msg fence first owns false YvT tab key val v(proj1 Ren)
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)
_ ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ M Visit)T K V(proj1 Q)(proj2 Q)Exec).
refine(YMx s en bs tx msg fence first h top owns log YH 0(proj1 R)Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia.
Qed.
End Qbn3.

Module QbxE.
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
Import QaA QgD Qas QY QT QU QRV QT9 QbC QaD QQ Qab Qdp QJ Qac Qag QAv Qbn3 QW1 QcU Qic QIr Qad Qbo QAy QcC QrE.
Open Scope N_scope.

Import alignment.
Import panLang.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YeQ7 {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
Yau en ->commit_rows t tx fence /\reg t /\Yau t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo J Cap Init Rows Run Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\Yau s).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C & R & W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(YfV s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(Yb8 s z E W). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDb s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YVK s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(YsY s z bs tx msg fence first owns h h(proj1 R)Fr W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(YaxW en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|]].
exact(Yj7w en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])Eval W).
- pose proof(YQn u v value Mu(YabG u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y1w en t P ret Map Run Lift Same Writers(conj Rows(conj Init Links))).
Qed.
End QbxE.

Module QdIb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qama QwC Qh3 Qch Qax Qt4.
Import QafO QbZs.
Local Abbreviation optional_body:=(Yh guestFn_get_account_optional).
Lemma Ygut {F}(en u:state 64 F)key actual:
code en=Yi ->Ya en(strlit "addr")key ->reached optional_body en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents optional_body en u setter C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_reads_only)optional_body en site x C ltac:(first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YbwV optional_body en key C ltac:(first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YaCo in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply YaPn in Args;
cbn[YJ]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[Ynp ?f]=>destruct(YA0 x f _ _ _(YN _ _ C _ _ Visit)Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn[YT0]in Arg;unfold Ya in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem YjSI {F}(s u:state 64 F):
code s=Yi ->reached optional_body s setter u ->
exists field holder tab key,(field=QfT.Ysz \/field=block_reads) /\
YDl u field holder tab key.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents optional_body s u setter
C ltac:(reflexivity)ltac:(reflexivity)At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_set_sites_checked)optional_body s site caller C ltac:(first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:YbdP args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;
destruct Here as[-> ->];change(negb(YbdP args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YbdP in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:Y8b ?f ?xs=true |- _ =>
rewrite(YaPn f xs H)in Enter;
destruct(YA0 caller f setter ls rt(YN _ _ C _ _ Visit)Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.

 
Theorem YjSA {F}(en:state 64 F)lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)arg:
mapped en ->(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")arg ->
(forall(call:state 64 F)dst,YZ call bs tx msg fence first owns ->Yau call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y6k call dst arg) ->
forall site args x body ls rt r z,
reached optional_body en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau call ->Yau z /\
Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->Qaq.YA b len a ->memory z a=memory call a.
Proof.
intros M Sub Addr Resolve site args x body ls rt r z At Here Enter call Ev Flow Cut Live Links.
pose proof(proj1 Live)as Reg.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ optional_body en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YjSI en call(proj1 M)Inside)as(field & holder & dst & key & Kind & Fields).
pose proof Reg as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(Ygut en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_introl Slot))as Q.
split.
+ exact(YaCZ call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)
dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)
Slot Mx Dst Key Val(or_introl Q)Ev).
+ refine(YbNS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live _(YaaE call owns dst arg Q)Dst Key Val Ev).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact Slot]].
- rewrite Bs in G;injection G as <-;pose proof(Ygut en call arg key(proj1 M)Addr Inside Key)as ->.
pose proof(Resolve call dst Reg Links(or_intror Slot))as Q.
split.
+ exact(YaCZ call z bs tx msg fence first owns true YaC
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val(or_introl Q)Ev).
+ exact(YbNS call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst arg(n2w 1)v owns
Sub Mx Live(or_introl Slot) (YaaE call owns dst arg Q)Dst Key Val Ev).
Qed.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Theorem Ygux input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start optional_body en ->reached QG.entry_call start optional_body en ->
evaluate(optional_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yau call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y6k call dst key) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YeWy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
optional_body ltac:(vm_compute;reflexivity)Yau mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(YaJh s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(YjSA en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & _).
split;[exact L|split;[exact R|contradiction]].
- intros child x z v Kind At Ev Cut Reg Q.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(Yc1C child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(YYS input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End QdIb.

Module QccN.
Import QY QaI.
Import Qnl Qa9y.
Import HostMemory.
Import QU.
Import Qu5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qkh Qas QT QdI QbC Qan QaK Qaj QQ Qab Qai QcO QJ QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qaa QN Qih QG Qaz QdZ QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QhC Qb9 QfR QbT Qdp Qaq QVf QUl QcU QaR QcC.
Import alignment.

Import QP7 QdIb Qbl9 QaNm Qnu QaG QTB Qad QJ3.
Theorem YdQ4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start(Yh guestFn_get_account_optional)en ->reached QG.entry_call start(Yh guestFn_get_account_optional)en ->
evaluate((Yh guestFn_get_account_optional),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

w2n(YE bs)+59<=w2n tx ->
Ya en(strlit "addr")key ->(YcL bs key \/Yb4 en bs tx msg fence first key) ->
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau en ->Ybr mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Gap Arg Mode(Reg & Cat)Links.
destruct Mode as[Sep|(Al & Low & X & RX & Address)].
- refine(Ygux input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg _(conj Reg Cat)Links).
intros x dst R L S;exact(Yc8Y x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key
(Yd8 x bs tx msg fence first _ owns R(fun p len O=>Included p len(or_introl O)))L Gap S Sep).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X Reg RX)as Both.
assert(Resolve:forall(x:state 64 HostMemory.HostMemory)dst,YZ x bs tx msg fence first wide ->Yau x ->
(Yj x tx 8=Word dst \/Yj x bs 72=Word dst) ->Y6k x dst key).
{ intros x dst R L S.
pose proof(Yu5 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yd8 x bs tx msg fence first _ wide R(fun p len O=>or_introl(Included p len(or_introl O))))L Gap)as Ix.
destruct(YkJ x bs tx msg fence first key
(conj Al(conj Low(ex_intro _ wide(conj R(or_intror Address))))) (proj2(proj2 Ix)))as(T & B).
apply YeRf.
destruct S as[Slot|Slot];[destruct T as(h & q & H & (_ & Eq) & Live & _ & Q)|destruct B as(h & q & H & (_ & Eq) & Live & _ & Q)];
exists h,q;refine(conj H(conj _(conj Live Q)));congruence. }
destruct(Ygux input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p len R=>or_introl(Included p len R))Arg Resolve(conj Both Cat)Links)
as((Rt & Ct) & Lt).
exact(conj(conj(Yd8 mid bs tx msg fence first owns wide Rt(fun p len R=>or_introl R))Ct)Lt).
Qed.
End QccN.

Module QcMI.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.

 
Import QaCS QlY QdV QN1 QNr Qqa Qaf3 QaI.
Section Marks.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Lemma YgRl(s t:state 64 F)key phase:
mapped s ->G s ->Y7S phase s tx key ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->G t.
Proof.
intros M R(hp & item & H & Slot & Row & Size & Phase)Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(Yc7 s hp h H Ptr)as ->.
destruct(YkP s t 8 "addr" tx(Yv item)key(proj1 M)Ts Slot Arg Run)
as(en & fin & ret & Dst & Key & Val & Entry & Ev & Exit).
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YJd phase s en tx key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(Yc7 en h0 hw H0 P)as ->.
assert(S:Yj en tx 8=Word(Yv item))by(rewrite(f_equal(fun z=>Yj z tx 8)Entry:Yj en tx 8=Yj s tx 8);exact(proj2 Slot)).
assert(Q:Y6k en(Yv item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Ya7R phase en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- refine(proj1(YbNS en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)ret owns
Cover Mx Live _(YaaE en owns _ key Q)Dst Key Val Ev)).
right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|exact S]].
- exact(YaCZ en fin bs tx msg fence first owns false(Build_record_table 8 20 24 32)
(Yv item)key(n2w 1)ret(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto)Links ltac:(intro E;discriminate E)
ltac:(left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.

Lemma YkCO(s t:state 64 F)key ret:
mapped s ->G s ->YV0 s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros M R(hp & item & H & Slot & Row & Size & Phase)Arg Run.
pose proof(proj1(proj1 R))as(h & os & fs & wm & Ptr & Al & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & v & actual & Entry & Exit & Bind & Dst & Key & Val & Ev).
unfold Ya in Bind,Arg;rewrite Arg in Bind;injection Bind as <-.
destruct(cross s en Entry R)as(Live & Links).
assert(Mx:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YCK s en bs key Entry(ex_intro _ hp(ex_intro _ item(conj H(conj Slot(conj Row(conj Size Phase)))))))
as(h0 & r & H0 & (_ & Eq) & Ready & _ & K).
pose proof(proj1 Live)as(hw & _ & _ & _ & P & A & _).
pose proof(Yc7 en h0 hw H0 P)as ->.
assert(S:Yj en bs 72=Word(Yv item))by(rewrite(f_equal(fun z=>Yj z bs 72)Entry:Yj en bs 72=Yj s bs 72);exact(proj2 Slot)).
assert(Q:Y6k en(Yv item)key).
{ exists h0,r;split;[exact H0|split;[rewrite S in Eq;injection Eq;auto|exact(conj Ready(Ya7R true en h0 r key Ready A K))]]. }
apply(cross fin t Exit);split.
- exact(proj1(YbNS en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop _ key(n2w 1)v owns
Cover Mx Live(or_introl S) (YaaE en owns _ key Q)Dst Key Val Ev)).
- exact(YaCZ en fin bs tx msg fence first owns true YaC
(Yv item)key(n2w 1)v(proj1 Live)ltac:(apply Cover;left;left;left;left;auto)
ltac:(apply Cover;left;left;right;auto)Links(fun _=>eq_refl)
ltac:(apply in_or_app;right;left;reflexivity)S Mx Dst Key Val(or_introl Q)Ev).
Qed.
End Marks.
End QcMI.

Module QcMJ.
Import QaV Qao.
Import List.
Import Qae.
Import QbC QhX.
Import ListNotations.
Import Qaq QJ Qbr Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfT QcT Qbb QT QU QafO Qc5 QQ Qab Qdp Qd7 QUl QaNm QN QaO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Parameters.
Import QaA QaUw Qa5t Qa9y Qa9x Qas QY QZ Qa9 QccM QcU QaG QaR Qar Qad Qbm QaT Qcd QcC QeE QbW QTB.


 
Theorem YeOs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop)spec:
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yau s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->
Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yau t) /\
forall b len a,owns b len ->Qaq.YA b len a ->memory t a=memory s a.
Proof.
intros Sub M Reg Links Member Off Slot Query Tab K V Run.
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
pose proof(YbLY s t bs tx msg fence first owns false spec dst key value ret
(proj1 Reg)B T Links ltac:(discriminate)Member Slot M Tab K V(proj1 Query)(proj2 Query)Run)as Lt.
assert(Support:YaLm s owns dst key).
{ intros hp r P Addr Ready;right.
destruct(proj2 Reg)as(h & parts & records & zones & old & fresh & index & H & _ & _ & Tx & Group & Strong & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ybg s tx _ _ spec Tx Member)as(xs & q & ys & Eq & (_ & Field) & Width & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya6 s h h r q Ready(proj1(proj1 Group q I)));congruence).
subst r;split;[apply Strong;[exact I|right;exists(record_offset spec);auto]|now rewrite Width]. }
destruct(YbNS s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop dst key value ret owns
Sub M Reg(or_intror(ex_intro _ spec(conj Member(conj Off Slot))))Support Tab K V Run)as(Rt & Keep).
exact(conj(conj Rt Lt)Keep).
Qed.
End QcMJ.

Module QbUg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qbn2 QcMJ QaCS QdI QcU QcC.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.

Theorem YgQT(s t:state 64 F)rv:
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(YbNR u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(Yaaq s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YbNR s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }

pose proof(Yd2C bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YeOs en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yv q)key(n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done & _).
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Lookup.
End QbUg.

Module Qb45.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qaw7 QbeR Qb9 Qas QT QU Qape Qan Qaj QN1 QNr Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac QarY QbPQ QafT Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.

Theorem YgQS input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n(YE bs)+64<=w2n arr+128 ->
Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->G ef.
Proof.
intros D start(out & Init & Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Gex.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Yg2G _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))
(Qaa.Yn _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl Hi Fit(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(YgQT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qb45.

Module QdIc.
Import Qag.
Import Qew.
Import Qas QTD Qajh QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qig QaiZ Q8M Qom QY Qah QhS QZ Qap Qxp QaD QaV QQ QjM Qv3 Qao QJ QKD Qsh QN QdO QG Qad Qam Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qni QnF QbZg QccK QaCS QaJp QmO Qas QcU QcC QdI QbC Qad Qae Qac Qaq.

Import Qbn2 Qa6N Qub QPb.
Import QaeV QbM.
Import QaEM QAv Qbo QaaU Qqa.
Import alignment.

 
Lemma Yknf(s x y:S):
fresh_step s x ->fresh_step x y ->fresh_step s y.
Proof.
intros(h & mid & [H P A L B T D E W] & K & Sx)
(q & top & [Q R Al U B1 T1 D1 E1 W1] & K1 & Sy).
pose proof(Yc7 x mid q P Q)as ->.
exists h,top;split.
- constructor;try assumption;try lia;try congruence.
intros a End;rewrite W1 by lia;exact(W a End).
- split;[intros k Ne;now rewrite K1,K|intros a Bound;now rewrite Sy,Sx].
Qed.

Lemma Yknd(s x y:S):
Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->
fresh_step s x ->fresh_step s y.
Proof.
intros G D E(h & top & [H P A L B T D0 E0 W] & K & Sx).
pose proof(f_equal fst G:memory y=memory x)as Mem.
pose proof(f_equal snd G:globals y=globals x)as Gl.
exists h,top;split.
- constructor;[exact H|unfold Yo;now rewrite Gl|exact A|exact L|now rewrite Gl|now rewrite Gl|congruence|congruence|intros;now rewrite Mem,W].
- split;[intros;now rewrite Gl,K|intros;now rewrite Mem,Sx].
Qed.

Section Quiet.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).

Lemma Ykne(s:S):Reg s ->fresh_step s s.
Proof.
intros((R & _) & _).
pose proof(proj1 R)as(h & os & fs & wm & Ptr & Al & Max & _).
exists h,h;split;[constructor;auto;lia|auto].
Qed.

Lemma Ykng(s t:S):
owns packet bytes ->w2n msg+176<=w2n packet ->mapped s ->Reg s ->fresh_step s t ->Reg t.
Proof.
intros Owned Room M((R & Links) & C)(hp & top & Frame & Keys & _).
assert(A:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;discriminate).
assert(I:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))by(apply Keys;discriminate).
split.
- split.
+ exact(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M R Owned Room Frame A I).
+ exact(YsY s t bs tx msg fence first owns hp top(proj1 R)Frame Links).
- destruct Frame as[H T Al Bounds _ _ D B Keep].
pose proof(proj1 R)as(h & os & fs & wm & Ptr & _ & _ & _ & Fit & Fm & Mf & Limit & _).
pose proof(Yc7 s hp h H Ptr)as ->.
refine(YLf dir tx(w2n arr+128)sel s t M C _ D B A I _).
+ intros q Q;rewrite(Yc7 s hp q H Q);exists top;exact(conj T(proj1 Bounds)).
+ intros b len _ _ End a(_ & L);apply Keep;lia.
Qed.
End Quiet.
End QdIc.

Module Qbsi.

Import QTD Qaa6 QdM.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qwh QaaU QPW Qb9 Qas Qcj QT QU QGP Qm7 QeJ QaK Qap Qcc Qgx QbQ Qaj QaD QaV QZh Qsb Qadp Qte QWe Qag0 QpV QKZ QQ QbZ QbS Qab Qai QcO QJ Qcn QeR QfY Qac QafD Qof Qakm Qakn Qiv Qsh Qaa QaG QN QG Qaz Qad Qam Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QdIc QaEM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:Ygv).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Context(sys:S)(lower:N)(ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Index:=(fun x=>YN4 x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition YeU5:=
forall en z v,reached Yz sys ec en ->lower<=clock z ->
Index en ->Layout en ->Reg en ->evaluate(ec,en)=(Some(panSem.Return v),z) ->Reg z.

Lemma YkD5 input ctxt s0 k ex ef v ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
reached Yz sys Yiu ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
Index ex ->evaluate(Yiu,ex)=(Some(panSem.Return v),ef) ->
Layout ex ->Reg ex ->YeU5 ->Reg ef.
Proof.
intros D start Sys Visit U P Time Before After Fe Gap Ix(target & Sponge & Order & (RM & Cache & Idx) & Addr & Target)Run Seed Init Code.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Q:=fun y:S=>rjbL ex ev rec y /\exists z,mapped z /\ Reg z /\ fresh_step z y).
enough(Result:Q ef).
{ destruct Result as(_ & z & Mz & Rz & Step).
exact(Ykng bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z ef Owned Room Mz Rz Step). }
refine(YZ4 ex ef v Q Mx Run _(fun x H=>proj2(proj2(proj1 H)))_ _).
- intros x y E Dom B(Bx & z & Mz & Rz & Step).
split;[exact(rjbL_data ex x y ev rec E Bx)|].
exists z;exact(conj Mz(conj Rz(Yknd z x y E Dom B Step))).
- intros x y Step(Bx & z & Mz & Rz & Prior).
split;[exact(YcnA x y ex ev rec Fe Gap Step Bx)|].
exists z;exact(conj Mz(conj Rz(Yknf z x y Prior Step))).
-
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached Yiu ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yb2z input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(YoF ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdD ex en _ _ eq_refl Idx)Order eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
+ exact(conj W(conj Buf(Yae7 input ctxt s0 k lower en z ec _ D U P Re YbF1 YbF0 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
+ assert(Rz:Reg z).
{ refine(Code en z val(Yn _ _ _ _ _ _ Visit In)ltac:(lia)_
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)_ Body).
* exists target;exact(conj Sponge(conj Order(conj
(conj(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(YiI ex en _ _ eq_refl Cache)(YdD ex en _ _ eq_refl Idx)))
(conj eq_refl(YCQ ex en _ _ _ Target eq_refl eq_refl eq_refl))))).
* exact(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room ex en Mx ltac:(repeat split;reflexivity)Init). }
exists z;exact(conj(YP _ _ _ _ Body Mx)(conj Rz
(Ykne bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel z Rz))).
Qed.

Lemma YgQK input ctxt s0 k ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped sys ->YG ev ->w2n rec+104<=w2n ev ->YeU5 ->
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached Yz sys p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->Reg x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
Index(set_locals ls(dec_clock x)) ->Reg z.
Proof.
intros D start Site U P Before After Ms Fr Gap Code f args x p ls rt out z Kind Reach Bx Old Rx Enter Eval Good Lz Idx.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
pose proof(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room x en Men ltac:(repeat split;reflexivity)Rx)as Ren.
destruct Enter as(vs & _ & Found & _).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(Code en z rv Reach Lz Idx Len Ren Eval).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(YkD5 input ctxt s0 k en z rv ev rec D Site Reach U P Lz Before After Fr Gap
(rjbL_data en x en ev rec eq_refl Bx)Idx Eval Len Ren Code).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YaQr en z ex C Eval).
Qed.

End TrackCache.
End Qbsi.

Module QbD9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY Qaw7 QbeR Qb9 Qas QT QU Qape Qan Qaj QN1 QNr Qhk QrT QQ QbZ Qa6 Qab Qai QJ QeR QfY Qac QarY QbPQ QafT Qaa QaG QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbH bs tx log bo arr floor.


Definition Yex8(start:S)lower:=
forall en z v target,Ygo start(Yh guestFn_get_account)en ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
Ya en(strlit "addr")target ->
Y7S true en tx target ->YV0 en bs target ->G en ->G z.

Lemma YkEm input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start(Yh guestFn_ext_code_of)ex ->
lower<=clock ef ->w2n(YE bs)+64<=w2n arr+128 ->
Ya ex(strlit "addr")target ->Y7S true ex tx target ->YV0 ex bs target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ex ->
Yex8 start lower ->G ef.
Proof.
intros D start(out & Init & Path)Time Early Addr TKey BKey Run Gex Getter.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ex en eq_refl Gex)as Gen.
pose proof(Getter en z v1 target
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))
Body ltac:(lia)eq_refl(YJd true ex en tx target eq_refl TKey)
(YCK ex en bs target eq_refl BKey)Gen)as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1 Ge2))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(YgQT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds en2 z2 v2 Me2 Sk Early Ge2 Body2)as G2.
apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u2 last2 Final).
exact(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns z2 u2 eq_refl G2).
Qed.

Theorem YgJD input ctxt s0 k lower sys(sel:word 64->N->Prop)cacheTag workspace kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start Yz sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n bs<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->
(forall p len,sel p len ->owns p len) ->
Yex8 start lower ->
YeU5 cacheTag bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel sys lower workspace kb X.
Proof.
intros D start(out & Init & Path)U P Nib Sp Pl Low Early Sub Getter ex ef v Reach Time
(target & Sponge & Order & (RM & Cache & Idx) & Addr & Lookup)_(Reg & Covered)Run.
assert(Origin:Ygo start(Yh guestFn_ext_code_of)ex)
by(exists out;exact(conj Init(Qaa.Yn _ _ _ _ _ _ Path Reach))).
pose proof(Qaa.Yn _ _ _ _ _ _ Init(Qaa.Yn _ _ _ _ _ _ Path Reach))as At.
split.
- destruct Lookup as[(Hi & Fit)|(T & B)].
+ exact(YgQS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Cover Room Bounds input ctxt s0 k ex ef v lower target D Origin U P Time Nib Sp Pl Early Addr Hi Fit Run Reg).
+ exact(YkEm input ctxt s0 k ex ef v lower target D Origin Time Early Addr T B Run Reg Getter).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel ex ef Mx Covered _ Dom Byte _ _ _).
+ intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_ext_code_of)ex ef(w2n hp)_(proj1 Mx)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q & Q & Span).
exists q;exact(conj Q(proj1 Span)).
+ refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Yh guestFn_ext_code_of,ex)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ intros p len O Above _ q Cell.
destruct Cell as(L & H).
refine(proj1(history_ext_lookup input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target
D At U P Time Sponge RM Cache Idx Order Addr Lookup Run ex q ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1(proj1 Reg))|]].
split;[lia|exists p,len;exact(conj(Sub p len O)(conj L H))].
Qed.
End Lookup.
End QbD9.

Module Qc7M.
Import QaO Qam.
Import QfR QfY.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Import QcMI QaCS QNr QN1 QRr QaG Qbf Qb9 Qn5 QKg QdV QaB Qip Qcp QaT Qac QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Ymp opt).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem YkDE input ctxt s0 k lower(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygo start opt s ->evaluate(opt,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya s(strlit "addr")key ->Y7S true s tx key ->YV0 s bs key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Origin Run Time Addr Phase Block R.
pose proof Origin as(out & Init & Path).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root opt s)as Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
set(builder:=BuilderKeyBuffer buf)in *.
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yd8 s bs tx msg fence first _ owns(proj1(proj1 R)) (fun b len W=>Cover b len(or_introl W))). }
pose proof Run as Whole.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
pose proof(YgRl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover s u key true Ms R Phase Addr Mark)as Gu.
destruct(Yang true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(Yapz s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Block(or_introl eq_refl)Ms Addr Mark)as BlockU.
assert(AtTail:reached opt s tail u).
{ exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Ms AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(cross u t Same Gu).
- apply(cross last t Exit).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YgRl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover mark marked key false Mm
(cross u mark Entry Gu)(YJd false u mark tx key Entry PhaseU)AddrM MarkM)as Gz.
pose proof(Yapz mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm(YCK u mark bs key Entry BlockU) (or_introl eq_refl)Mm AddrM MarkM)as BlockZ.
pose proof(path_mapped _ _ _ _ Ms AtBlock)as Mz.
destruct(YoL _ _ marked last key value AtBlock(proj1 Mz)
(YCw mark marked key AddrM MarkM)Read)
as[Frame|(m & z & before & done_ & v & AtMark & E & K & Write & Next & _ & Witness & Body & End)].
+ exact(cross marked last Frame Gz).
+ apply(cross done_ last End).
pose proof(YkCO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover m z key v
(path_mapped _ _ _ _ Ms AtMark) (cross marked m E Gz)
(YCK marked m bs key E BlockZ)K Write)as Gm.
destruct(cross z before Next Gm)as(Reg & Links).
destruct(YYS input ctxt s0 k _ s _ before pl D Origin Witness Nib)as(nib & Bound & Gap).
pose proof(Yn _ _ _ _ _ _ Root Witness)as At.
pose proof(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Witness Whole Body))as Cut.
split.
* exact(account_witness_mode false _ input ctxt s0 k before done_ lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib value owns
(or_introl eq_refl)Prefix D At Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Body Cut).
* exact(Yc1C _ input ctxt s0 k before done_ lower bs tx msg fence first nib value owns(or_introl eq_refl)Prefix D
At Bound ltac:(lia)U P(proj1 Reg)Body Cut Links).
Qed.
End Lookup.
End Qc7M.

Module Qb46.
Import QccN QhC Qb9 QeD Qaz.
Import QaO Qam.
Import QfR QfY.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Import QcMI QaCS QNr QN1 QRr QaG Qbf Qb9 Qn5 QKg QdV QaB Qip Qcp QaT Qac QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Ymp opt).
Import QbD9 Qc7M QoD Qc2 Qe4 QbL Qi7 Qgh QbN Qau QrB QAv QbM.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem YdQ5 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
w2n(YE bs)+59<=w2n tx ->
forall s t ret key,Ygo start(Yh guestFn_get_account)s ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->G s ->G t.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room Gap s t ret key(out & Init & Path)Run Time Addr Key R.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ pose proof(cross s en eq_refl R)as Re.
refine(YdQ4 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid value key
D U P Nib Sp Pl Floor Arr _(Yn _ _ _ _ _ _ Root Read)Get _ Room Cover Gap _ _(proj1 Re)(proj2 Re)).
- exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm.
- destruct Key as[K|K];[now left|right].
exact(Yb2 s en bs tx msg fence first key(Ya1 s en _ _ _ _ _ eq_refl)K). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t(eq_trans Frame(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(QrB.returning_empty_account_heap_frame start b u hp Map(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next & Alloc & Keys).
split.
- refine(YgJ b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YsY b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End Qb46.

Module Qc7N.
Import Qac Qad QaK Qb43 QaEM QaJp Qaq Qah Qcm Qew QdY QaD.
Import HostMemory.
Import Qau.
Import QcMH Qa5Z Qbl9 QfR Qaz Qnl QY QYy Qb9 Qh5 QeD.
Import Qu5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qas QT QU QdI Q8O QbC Qan Qaj QQ Qab Qai Qdp Qbn QJ QUl QVf QAv QbxE QW1 QcbT QcU QhK Q7X QavA Qaa QN QG QAy QaJe Q1m QdZ QcC.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.

Import QaCS Qb46 QaR QazK QPl QhC QbZ QbM.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).

 
Theorem YgQM input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start increment en ->reached QG.entry_call start increment en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor(out & Init & Path)Root Room Sub Arg Key Names Geo GapKey Reg Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Extend:exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
YZ en bs tx msg fence first wide /\
(Yb5 20 wide key \/YcL bs key)).
{ destruct Key as[Sep|(Al & Low & X & RX & Address)].
- exists owns;exact(conj(fun _ _ H=>H)(conj(proj1 Reg)(or_intror Sep))).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
exists wide;exact(conj(fun _ _ H=>or_introl H)(conj Both
(or_introl(YbpS en bs tx msg fence first key wide Both(or_intror Address)Al)))). }
destruct Extend as(wide & Incl & Both & Query).
assert(Cover:forall b len,base b len ->wide b len)by(intros;apply Incl;now apply Sub).
set(G:=fun x:state 64 HostMemory.HostMemory=>Ybr x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yau x).
assert(Ge:G en)by exact(conj(conj Both(proj2 Reg))Links).
assert(Read:forall g z v,reached increment en getter g ->Yl g=Yl en ->
Ya g(strlit "addr")key ->evaluate(getter,g)=(Some(panSem.Return v),z) ->G z).
{ intros g z v At E Addr Get.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Time.
refine(YdQ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide Cover
input ctxt s0 k lower D U P Nib Sponge Bl Floor Arr Room GapKey g z v key
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path At)))Get ltac:(lia)Addr _
(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en g E Ge)).
destruct Key as[Sep|Created];[now left|right].
exact(Yb2 en g _ _ _ _ _ _(Ya1 en g _ _ _ _ _ E)Created). }
unshelve epose proof(Yasa en t ret key Me Arg _ Run)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Addr Get.
destruct(proj1(proj1(Read g z val V E Addr Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Rz & Lz).
pose proof(YP _ _ _ _ Get(path_mapped _ _ _ _ Me Visit))as Mz.
destruct Fresh as[H T Al Span Keys Dom Byte Keep High].
assert(Gu:G u).
{ split;[|exact(YsY z u bs tx msg fence first wide hp top(proj1 Rz)Frame Lz)].
refine(YgJ z u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mz Rz
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Frame _ _);apply Keys;discriminate. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
pose proof(YlK increment en _ u log(proj1 Me)ltac:(split;vm_compute;reflexivity)At Names)as J.
pose proof(YfO4 input ctxt s0 k u last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key v
D(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)A Query Cover Room J Geo(proj1 Gu)Body ltac:(lia) (proj2 Gu))as Final.
destruct(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last t End Final)as((Tables & Cat) & L).
exact(conj(conj(Yd4 t bs tx msg fence first wide owns Incl Tables)Cat)L).
Qed.

Theorem covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key d(sel:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start Yz d ->reached Yz d increment en ->
Ybu en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "addr")key ->Ycv bs tx msg fence first en key ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n log ->evaluate(increment,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let Q:=YCS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
Q en ->Q t.
Proof.
intros D start base U P Nib Sponge Bl Arr Floor(out & Init & Path)Visit Ix Sub Room Cover Arg Key Names Geo Gap Run Time Q(Reg & Covered).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(Yn _ _ _ _ _ _ Root Visit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split.
- exact(YgQM input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret key
D U P Nib Sponge Bl Arr Floor(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Visit)))At Room Cover Arg Key Names Geo ltac:(destruct Geo as(BL & LB & BA & AT & AF);lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(YLf dir tx(w2n arr+128)sel en t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold Yo in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_increment_nonce)en t(w2n hp)_(proj1 Ms)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_increment_nonce,en)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
* intros b0 len Own High End watch Cell.
destruct Geo as(BL & LB & BA & AT & AF).
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_nonce_word owns b0 len watch input ctxt s0 k d en t key lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
D Root Visit U P Ms Ix Arg Key(proj1 Names)ltac:(lia)Run Time(proj1(proj1 Reg)) (Sub b0 len Own)Cell _ _ _ _);
unfold YA in Cell;lia.
Qed.
End Qc7N.

Module QbAI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import extra.
Import QdV QaA QgD QbL QaB Qas QY QT QU QMJ QafO QbC QQ QsS QajW QjK Qac Qag QaNm QcU Qic Qh5 QaR QN Qar QaO Qbm QaT Qav QcC.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YgCC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
Ya3J s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yau s ->Yau t.
Proof.
intros regular reg Base M(Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybg s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(YdR 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(YdR 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply YoG in Tail;subst t.
destruct(YkP s mid 56 "addr" tx(Yv stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yv stored)).
{ change(Yj(Yl en)tx 56=Word(Yv stored));rewrite Entry;exact(proj2 Slot). }
intro Links.
assert(G:YZ en bs tx msg fence first wide).
{ exact(proj1(YfV s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(L:Yau en)by exact(Yb8 s en Entry Links).
apply(Yb8 fin(empty_locals mid)Exit).
exact(YbLY en fin bs tx msg fence first wide false spec(Yv stored)key(n2w 1)value G
ltac:(left;apply Base;left;left;left;left;auto)ltac:(left;apply Base;left;left;right;auto)
L ltac:(intro FalseEq;discriminate FalseEq)Member Cell Me Dst K V(proj1 Query)(proj2 Query)E).
Qed.
Theorem YdLK {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybr u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
YafA en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(YsS(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
Yau s ->Yau t.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YaNf en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y35 s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(YfV s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:YZ call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(YEO s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Ya3J call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(Yd4 call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
intro Links.
apply(Yb8 fin(set_locals(locals s)fin)eq_refl).
exact(YgCC call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute(Yb8 s call eq_refl Links)).
Qed.
End QbAI.

Module Qb47.
Import Qac Qad QaK Qb43 QaEM QaJp Qaq Qah Qcm Qew QdY QaD.
Import HostMemory.
Import Qau.
Import QcMH Qa5Z Qbl9 QfR Qaz Qnl QY QYy Qb9 Qh5 QeD.
Import Qu5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qas QT QU QdI Q8O QbC Qan Qaj QQ Qab Qai Qdp Qbn QJ QUl QVf QAv QbxE QW1 QcbT QcU QhK Q7X QavA Qaa QN QG QAy QaJe Q1m QdZ QcC.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.

Import QaCS Qb46 QaR QazK QPl QhC QbZ QbM.
Local Abbreviation increment:=(Yh guestFn_increment_nonce).

Import QzY QaJT QeH Qas Qks Qbiw Qap4 QMa Qbix Qan QaK QbZ Qab Qai QJ Qcn QaX7 Qa5T Qof Qiv Qaa QN QG Qaz.
Import QdV QaA QaB QhC Qb9 Qbuc QTB QY QT QU QQ Qac Qag Qh5 QxQ Qaq QdY Qar QaO Qad Qbm QaT Qcd Qav Qae.
Import Qb43 ReceiptHistoryCoveredDestroy ReceiptHistoryRelocationStep QaD QaR.
Local Opaque evaluate guestAst Yi.

Import QbxC Qc7N Q1b QbAI Qcv2 QafO QqG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgQO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(sel:word 64->N->Prop)m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
Ygo start Yz d ->reached Yz d YfX s ->
evaluate(Yz,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n log ->(forall b len,sel b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Yb4 s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(YfX,s)=(None,z) ->
let Q:=YCS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns sel in
Q s ->Q z.
Proof.
intros D start builder base U P Nib Sponge Bl Arr(out & Init & Path)Rd DRun Cut M T J Geo Gap Sub Room Cover Cm Cell K Kind Sp Pre Q(Reg & Covered).
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof Geo as(BL & LB & BA & AT & AF).
split.
- destruct(YaYh s z m ca(proj1 M)Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ync s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(YaAg input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(Ync b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(YQZ c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(Yb2 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ync v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(Ya4 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).

assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd).
destruct(YUr input ctxt s0 k d _ a bs pl rows n bo arr tx log builder msg fence first D Root Ra(proj1 Ta)Ja)
as(_ & Buf & _ & _ & Cap).
pose proof(@YsO HostMemory.HostMemory bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns)as Frame.
pose proof(Frame s a A Reg)as Ga.
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra DRun Del)as TimeA.
pose proof(YeQU a b lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret
Ma Cover Room(conj Ja Cap)Geo Buf ltac:(lia) (proj1 Ga)Del ltac:(lia) (proj2 Ga))as Gb.
pose proof(Frame b c B Gb)as Gc.
assert(Key:Ya3J c bs tx msg fence first owns).
{ destruct Kc as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY c bs tx msg fence first owns X(proj1(proj1 Gc))RX)as Both.
exists ca,X;exact(conj Addr(conj Both(YbpS c bs tx msg fence first ca wide Both(or_intror Address)Al))). }
pose proof(proj1(proj2(YfJb c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc(proj1 Gc)Key Mark)))as Rv.
pose proof(YgCC c v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns rv
Cover Mc(proj1 Gc)Key Mark(proj2 Gc))as Lv.
pose proof(Frame v e E(conj Rv Lv))as Ge.
destruct(YUr input ctxt s0 k d _ e bs pl rows n bo arr tx log builder msg fence first D Root Re(proj1 Te)Je)
as(_ & _ & _ & _ & CapE).
apply(Frame f z F).
exact(YgQM input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns e f r ca
D U P Nib Sponge Bl Arr ltac:(lia) (ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Path Re)))
(Yn _ _ _ _ _ _ Root Re)Room Cover Arg(or_intror Ke) (conj Je CapE)Geo ltac:(lia)
(proj1 Ge)Inc ltac:(lia) (proj2 Ge)).
- destruct(evaluate_invariants _ _ _ _ Pre)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel s z M Covered _ Dom Byte _ _ _).
+ intros h H.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Ptr & _ & Max & _).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(YWE YfX s z(w2n hp)_(proj1 M)
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Pre Logic.I)as(top & Pt & Span).
exists top;exact(conj Pt(proj1 Span)).
+ refine(Yao(strlit "bal_accounts")YgW _(YfX,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(YfX,s)(proj1 M)_ _ _ Pre);vm_compute;reflexivity.
+ intros b len Own High End watch W.
pose proof(proj1(proj1 Reg))as(_ & _ & _ & _ & _ & _ & _ & _ & TxFence & FenceMsg & _).
refine(history_creation_prelude owns b len watch bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J ltac:(lia)Cm Cell K Kind Sp Pre(proj1(proj1 Reg)) (Sub b len Own)W _ _ _ _);
unfold YA in W;lia.
Qed.
End Qb47.

Module QccO.
Import Qan Qad.
Import QaA QbC.
Import Qb47 QaEM QmO QaCS QdI Qu5 QdZ Qh5 QaR.
Import QdM Qv1.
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
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX Qof QIz Qiv Qw4 Qaa QN QkW QG QQG Qaz Qaw.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YkC8 sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex cell dir floor packet stop owns(chosen:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let base:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->
Ygo start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YbH bs tx log bo arr floor ->
w2n(YE bs)+64<=w2n log ->(forall b len,chosen b len ->owns b len) ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
let Q:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in
Q w ->Q last.
Proof.
intros D start builder base U P Nib Sponge Bl Arr Under Rd Body Cut Journal Geo Gap Sub Room Cover
((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Run Q(Reg & Covered).
destruct Under as(out & Init & Route).
pose proof(Yn _ _ _ _ _ _ Init Route)as Root.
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
destruct(evaluate_invariants _ _ _ _ Run)as(Dl & _ & ByteLast & _).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz & _ & B & _).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite ByteLast,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
assert(Qs:Q s)by exact(conj(YsO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w s Frame Reg)
(Ym8 _ _ _ _ w s Frame Covered)).
pose proof(YgQO bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns chosen m ca input ctxt s0 k lower a u s z
D U P Nib Sponge Bl Arr(ex_intro _ out(conj Init Route))Path Body Cut Ms Ts Js Geo Gap Sub Room Cover Cms CellS Ks Kind Sps Pre Qs)as Qz.
refine(YaQA bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room z last(YP _ _ _ _ Pre Ms)Dom Byte _ Older Qz).
intros name _;now rewrite(f_equal snd Data:globals last=globals z).
Qed.
End TrackCache.
End QccO.

Module QccP.
Import QaCS QaEM QmO Qab.
Import Qv1 QdM.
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
Import Qig QT Qah QeO QfF Qce QZ QbF Qap QaE QaD QbK QaV QQ QdW QJ Qac Qof Qiv Qw4 Qsh Qni QN Qaer QmS QwQ Qad.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Start.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Step:=(YCS bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Lemma YaKD(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq(G & Reads);split.
- exact(YsO bs pl rows n bo arr tx log buf cell dir lo msg fence first packet stop owns x y Eq G).
- exact(Ym8 _ _ _ _ x y Eq Reads).
Qed.
Lemma YgQ0(s t:S)ev rec ret:
mapped s ->Ybd s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YRV _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YaKD z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(YsT st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
apply(YaKD u before Res).
exact(YaQA bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room st u Mst D Byte Keys
(fun a Bound=>Words a ltac:(lia)) (YaKD z st Hst(Keep en z _ Site Entry B eq_refl))). }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(YIT _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(YaKD last t End).
refine(YaDg bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room before last
_(conj G(conj D(conj Byte Low)))Prev).
change(mapped(Yl before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(YP _ _ _ _ B Men).
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(YP _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YP _ _ _ _ B Men).
Qed.
End Start.
End QccP.

Module Qb48.
Import QbM QdJ.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QbW QaO Qe0.

Import Qa5W QmO QaOL QakC QcU QcC Qeb QabO.
Import Qa90 QaJp.
Import Qnq QaEM Qas QaA Qqa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YdRb(s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first(owns:word 64->N->Prop)packet bytes hp top sel:
mapped s ->(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs<=w2n arr+128 ->Yo s hp ->
YCS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YCS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel t.
Proof.
intros M Sub Floor Ptr0(((Runtime & Cat) & Links) & C0)End Al Grow Keys Dom Byte Mem.
destruct Runtime as(h0 & old & fresh & warm & Layout).
pose proof(Yc7 s hp h0 Ptr0(proj1 Layout))as ->.
change(YFq s bs tx msg fence first hp old fresh warm owns)in Layout.
assert(Lay:Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(Sub b k O)P0)]. }
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a(YHe s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
assert(Low:forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a).
{ pose proof Layout as(_ & _ & _ & _ & TF & FM & Top & FH & _);intros;apply Mem;lia. }
pose proof C0 as(h & parts & records & zones & ix & Ptr & Frozen & Span).
pose proof Layout as(H & _ & _ & _ & Fit & _ & _ & _ & Bs & Ts & _).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Cold:forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i & b & n0 & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split;[split;[split|]|].
- refine(Yb16 s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
- refine(YbrU s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm
(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
* cbn;tauto.
* cbn;tauto.
* intros b len P a C;pose proof(Span b len P)as(_ & L & Hi).
unfold YA in C;apply Low;lia.
- exact(Ya7e s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow)
(eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
- refine(YLf dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+ intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as <-;exists top;exact(conj End(proj1 Grow)).
+ cbn;tauto.
+ cbn;tauto.
+ intros base len Own High Hi watch Cell;apply Low;unfold YA in Cell;lia.
Qed.
End Qb48.

Module QdId.
Import Qb48 QaEM Qig Qew QbM QcU QaA.
Import Qv1 QdM.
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
Import QIQ QaPh QyV QMx QacN Qas QcA Qah Qcr Qau Qc5 Qan Qap QaE Qaj Qcu QaD QfE QQ QhN QQN QdW Qaf Qao QJ Qbv Qiv Qsh Qaa QN QdY QG QlK.
Import Qv1 QdM.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Lemma YkDu input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG child ->YD x child ->scratchStart<=w2n floor ->YgE x child floor ->
Reg x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Reg y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(Y9r x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Below.
refine(YXr input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
refine(YdRb x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp top sel Mx Sub Low Ptr Init Stop Align Span _ Dom Byte Keep).
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run));apply All;cbn;tauto.
+ refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
Lemma YkDr input ctxt s0 k(p:S)child ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YD p child ->YG child ->
w2n YF<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
forall site args,YJ site(strlit "run_precompile")args ->
YcC prologue p Reg site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Front Le World site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YgL)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1(proj1 Init)))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
destruct(YWn x y(strlit "run_precompile")args YgL ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop & End & Span).
assert(SB:sourceBase<=w2n YF)by(vm_compute;discriminate).
assert(Range:Yf4 en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yad _ _ _ D)as Base.
assert(Pure:YhO YgL=true)by(vm_compute;reflexivity).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(YgL,en)Hit Pure _ _ Run(YZo r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(W:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)prologue p _ _ Cp eq_refl Visit));exact World. }
refine(YdRb x y bs pl rows n bo arr tx log buf cell dir lo msg fence first owns packet bytes hp stop sel(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Sub Low Ptr Init End Align Span _ Dom Byte _).
2:{ intros a Above Below;exact(Yair input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim ltac:(lia)Below Run Flow). }
- intros name[<-|[<-|[<-|[<-|[]]]]].
1,2:assert(All:forall key,List.In key YqZ ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(Yao _ _ Cl(YgL,en)C B _ _ Run));apply All;cbn;tauto.
+ refine(Yao(strlit "bal_accounts")YgW _(YgL,en)C _ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(YgL,en)C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Effects.
End QdId.

Module QbK1.
Import Qv1 QdM.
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
Import alignment.
Import Parameters.
Import Qma QDj QLW QKJ QWK QY QT Qel Qb8 QeJ Qan QaK QZ Qap QbV Qcc Qgx QbQ QaD QaV QhE Qbr QpV QQ QjR QbS Qab Qai QcO Qao QJ Qbv Qac Qag Qof Qccx Qiv Qw4 QkZ QN QG Qet Qk5 Qad Qaw Qae Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QKD QPb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

 
Section Registered.
Context(cacheTag:Ygv)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->Yk5 x y ->G x ->G y).
Local Abbreviation Q:=(YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\YoX h x ev).
Definition YaUC(x:S):=exists y,mapped y /\Yk5 y x /\G y.

Lemma Yajk x:mapped x ->G x ->YaUC x.
Proof. intros M H;exists x;refine(conj M(conj _ H));repeat split;reflexivity. Qed.

Lemma YbdK x:YaUC x ->G x.
Proof. intros(y & M & O & H);exact(Keep y x M O H). Qed.

Lemma YbXs x z:Yk5 x z ->YaUC x ->YaUC z.
Proof.
intros(A & B & C & D)(y & M & (E & F & J & W) & H).
exists y;refine(conj M(conj _ H)).
split;[now rewrite A|split;[now rewrite B|split;[now rewrite C|]]].
intros q L;now rewrite D,W.
Qed.

Lemma YkEc f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw h ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab h ev ->Y7 h ->Layout h ->G h ->
(forall site f args,Ydv YhZ f=true ->YJ site f args ->
forall x p ls rt rv z,reached(YdN(Yh f0))h site x ->Q x ->G x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
Yaf rv ->Q z /\G z) ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(Yayv h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\YaUC x).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(YzH cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(YbXs x y Heap Snap). }
assert(Inv:((Ykc h pre bs tx msg fence first ev rec a /\Tracked pre) /\Yab pre ev /\Y7 pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch & Ext & Snap) & BG) & Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (YbdK _ Snap)Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YP _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yajk z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yajk h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(YbdK _ Snap)Word))).
intros q[[(i & I & ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QbK1.

Module Qb49.
Import QdId QbK1 QPb.
Import Qb48 QaEM Qig Qew QbM QcU QaA.
Import Qv1 QdM.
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
Import QIQ QaPh QyV QMx QacN Qas QcA Qah Qcr Qau Qc5 Qan Qap QaE Qaj Qcu QaD QfE QQ QhN QQN QdW Qaf Qao QJ Qbv Qiv Qsh Qaa QN QdY QG QlK.
Import Qv1 QdM.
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
Import QIQ QaFT QaCL QyV QaM0 QMx QaNs Qas QeL QT Qah Qcr Qc5 Qj7 QZ Qap Qko QaE Qaj QaD QaV QQ Qab Qd7 QkG Qv5 QdW Q07 Qaf Qao QJ Qbv Qag Qiv Qw4 Qsh QXv Qaa QN QdY QG QlK.
Open Scope N_scope.
Import QoC Ql0 Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Effects.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(lo:N)(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation Reg:=(YCS bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel).
Hypothesis Sub:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis Low:w2n bs<=w2n arr+128.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma YgQZ input ctxt s0 k(p z:S)child floor lower r ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YD p child ->YG child ->scratchStart<=w2n floor ->YgE p child floor ->
(forall w,w2n floor<w2n w ->Yw2 p w) ->
w2n YF<=w2n ws ->w2n ws<=w2n bs ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
Reg p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Reg t) ->
Reg z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Front Le World Init Run Flow Time Move.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yd9 YFt prologue=true)by(vm_compute;reflexivity).
set(Tracked:=YaUC Reg).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(YbXs Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(YbdK Reg(YaDg bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Owned Room))as Force.
refine(Force z(YtX prologue p Tracked Data YFt _ Mp _ Check p r z(reached_root _ _)(Yajk Reg p Mp Init)Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(Yajk Reg y(YP _ _ _ _ Body Mx)_).
destruct(Y1u f Name)as[->|[->| ->]].
- exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(YkDr bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k p child ws D Root Ev Fr Front Le World site args Here x b ls rt v y At(Force x Prev)Enter Body Good).
- assert(F:YgE x child floor).
{ apply(YtZ p x child floor Fr Fresh).
intros w Later.
refine(YYA input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YD x child).
{ unfold YD;rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcG x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv & ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcr.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

exact(YkDu bs pl rows n bo arr tx log buf cell dir lo msg fence first packet bytes owns sel Sub Low
input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F
(Force(set_locals ls(dec_clock x)) (Data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body).
Qed.
End Effects.
End Qb49.

Module Qc7O.
Import QcMH Qa5Z Qbl9 QfR Qaz Qnl QY QYy Qb9 Qh5 QeD.
Import Qu5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaA Qas QT QU QdI Q8O QbC Qan Qaj QQ Qab Qai Qdp Qbn QJ QUl QVf QAv QbxE QW1 QcbT QcU QhK Q7X QavA Qaa QN QG QAy QaJe Q1m QdZ QcC.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Opaque evaluate Yi guestAst.

Theorem YfPo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start move en ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->(Yb5 20 owns sender \/YcL bs sender) ->(Yb5 20 owns recipient \/YcL bs recipient) ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo GapKey Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym2 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto).
refine((fun result=>conj(proj1 result)(proj1(proj2 result)))
(YeZc en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _(fun _=>False)
Yau lower ret _ Me Links Init
(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun _ E=>False_rect _ E)_ Run Cut)).
- intros x z h top _ R Frame Upper W.
exact(YsY x z bs tx msg fence first owns h top(proj1 R)Frame W).
- intros b u v value[->| ->]At Body Time Reg Held.
+ assert(O:Ygo start getter u).
{ destruct Origin as(o & V & Earlier);exists o;exact(conj V(Yn _ _ _ _ _ _ Earlier At)). }
assert(Key:exists key,Ya u(strlit "addr")key /\(Yb5 20 owns key \/YcL bs key)).
{ destruct(YSL en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
assert(End:reg v /\Yau v).
{ destruct Operand as[Query|Sep].
- exact(YaP8 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub(ex_intro _ key(conj Addr Query))
(Y8t _(or_intror(or_introl eq_refl))u lower bs tx msg fence first owns key(path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Addr Query)Reg Held).
- refine(YdD1 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Floor Arr O To Body Time Room Sub Addr _ Reg Held).
intros call dst Rc Lc Slot.
exact(Yc8Y call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key
(Yd8 call bs tx msg fence first _ owns Rc(fun p len H=>Sub p len(or_introl H)))Lc GapKey Slot Sep). }
exact(conj(proj1 End)(conj(proj2 End)(fun _ E=>False_rect _ E))).
+ assert(Key:exists key,Ya u(strlit "addr")key /\(Yb5 20 owns key \/YcL bs key)).
{ destruct(YND en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
destruct(YfO4 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
D(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ Me At)Addr Operand Sub Room(J _ u At)Geo Reg Body Time Held)as(End & L).
exact(conj End(conj L(fun _ E=>False_rect _ E))).
Qed.

Lemma YhjD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start move en ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->(Yb5 20 owns recipient \/YcL bs recipient) ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QS as[Sep|(Al & Low & X & RX & Address)].
- exact(YfPo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient(or_intror Sep)QR Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YbpS en bs tx msg fence first sender wide Both(or_intror Address)Al)as Query.
assert(Other:Yb5 20 wide recipient \/YcL bs recipient).
{ destruct QR as[(Fit & Read)|Sep];[left|now right].
split;[exact Fit|intros a W;destruct(Read a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct(YfPo input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient(or_introl Query)Other Names Geo Gap
(conj Both(proj2 Init))Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(Yd4 t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.

Theorem Ygz2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start move en ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->Ycv bs tx msg fence first en recipient ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
destruct QR as[Sep|(Al & Low & X & RX & Address)].
- exact(YhjD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_intror Sep)Names Geo Gap Init Run Cut Links).
- set(wide:=fun p len=>owns p len \/X p len).
pose proof(YhY en bs tx msg fence first owns X(proj1 Init)RX)as Both.
pose proof(YbpS en bs tx msg fence first recipient wide Both(or_intror Address)Al)as Query.
destruct(YhjD input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room(fun p len H=>or_introl(Sub p len H))Sender Recipient QS(or_introl Query)Names Geo Gap
(conj Both(proj2 Init))Run Cut Links)as((Tables & Cat) & L).
exact(conj(conj(Yd4 t bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)L).
Qed.

Theorem Yitf input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygo start move en ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Ybt en log ->YbH bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yau en ->reg t /\Yau t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo Gap Init Run Cut Links.
exact(Ygz2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS(or_introl QR)Names Geo Gap Init Run Cut Links).
Qed.
End Qc7O.

Module QccQ.
Import Qc7O QccH QE0 QPb.
Import Qan Qvr.
Import QTN Qb46 QafT Qaz QhC.
Import Qa5Z QbUg Qbn2 QaCS QdI QcU QcC Qu5 QbC QaA QdZ.
Import Qb45 Qbsi QaEM QbKX QarY QaJp QmO Ql0 QWe QaK Qgx Qad Qiv Qaq Qah Qew QbM Qcm QaR Qar.
Import QZj QdM.
Import asm.
Import QdM Qv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm QhC QJu QTX Qb9 QNR Qht QeH Qas QY QT Qah Qau Qc5 QaK Qap Qbg QaU QaE Qaj Qba Qnl QaD Qzu Qb4 Qbk QaV QQ QbZ Qa6 Qab Qai Qbq Qc8 Qd7 QdW QB0 Qaf Qao Qs2 QJ Qcn Qiv Qw4 QS4 Qaa QaR QN Qaq QdY QG Qaz Qby.
Import Qnt QNS.
Open Scope N_scope.
Import QoC Ql0 Qar.



Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YgQ1 buf cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop)input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=YCS bs pl rows n bo arr tx log buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Ygo start prologue en ->Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
YbH bs tx log bo arr floor ->
w2n anchor+176<=w2n packet ->
(forall b len,Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->
(forall b len,sel b len ->owns b len) ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Yb4 en bs tx anchor fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Step t.
Proof.
intros builder Step D start U P Pro(out & Out & Origin)Nib Sp Pl Bounds Room Cover Sub Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop0 & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.QTX.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuU en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb1 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
pose proof(YgF en m block tx anchor fence first sender Preserve SR)as Sy.
pose proof(YgF en m block tx anchor fence first recipient Preserve RR)as Ry.
pose proof Bounds as(_ & JB & BA & AT & AF).
assert(Gm:Step m).
{ refine(YaDg block pl rows n bo arr tx j buf cell dir floor anchor fence first packet(w2n stop-w2n packet)owns sel
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room en m Me _ Old).
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Gm as(Reg & Covered).
assert(Jm:FLOOKUP(globals m)(strlit "journal")=Some(ValWord j))by now rewrite G.
assert(Cm:FLOOKUP(globals m)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by now rewrite G.
split.
- exact(Ygz2 input ctxt s0 k lower block pl rows n bo arr tx j buf cell dir floor anchor fence first packet stop owns m t v sender recipient
D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(Yn _ _ _ _ _ _ Origin Move)))At Room Cover Sender Recipient Sy Ry(conj Jm Cm)Bounds ltac:(lia) (proj1 Reg)Run Time(proj2 Reg)).
- destruct(evaluate_invariants _ _ _ _ Run)as(DomT & _ & ByteT & _).
refine(YLf dir tx(w2n arr+128)sel m t Ms Covered _ DomT ByteT _ _ _).
* intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp & os & fs & wm & Hptr & _ & Max & _).
unfold Yo in Hptr,H0;rewrite Hptr in H0;injection H0 as <-.
destruct(Yhk(Yh guestFn_move_ether)m t(w2n hp)_(proj1 Ms)
ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)
(ex_intro _ hp(conj Hptr(conj(N.le_refl _)Max)))Run)as(newhp & Hnew & Span).
exists newhp;exact(conj Hnew(proj1 Span)).
* refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
* refine(Yao(Yae false)YgW _(Yh guestFn_move_ether,m)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
* intros base len Own High End watch Cell.
pose proof(history_transfer_word owns base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At(proj1(proj1 Reg)) (Sub base len Own)Cell ltac:(lia)ltac:(lia)ltac:(unfold YA in Cell;lia)
Initial U P Run Time ltac:(lia)Sender Recipient Sy Ry Order ltac:(now rewrite G)Before BeforeTx Jm Cm)as(_ & _ & Keep).
exact Keep.
Qed.
End QccQ.

Module QdIe.
Import QbK1 Q6R QR9 Qxq Qbu.
Import Qv1 QdM.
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
Import alignment.
Import Parameters.
Import Qma QDj QLW QKJ QWK QY QT Qel Qb8 QeJ Qan QaK QZ Qap QbV Qcc Qgx QbQ QaD QaV QhE Qbr QpV QQ QjR QbS Qab Qai QcO Qao QJ Qbv Qac Qag Qof Qccx Qiv Qw4 QkZ QN QG Qet Qk5 Qad Qaw Qae Qa7.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QKD QPb.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

 
Section Registered.
Context(cacheTag:Ygv)(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Context(G:S->Prop)(Keep:forall x y,mapped x ->Yk5 x y ->G x ->G y).
Local Abbreviation Q:=(YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Layout:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x /\YoX h x ev).
Lemma YkD0 f0 pre r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw h ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab h ev ->Y7 h ->Layout h ->G h ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->
(f=strlit "get_account" ->QR9.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark YbU(Yh f0))h site x ->Q x ->G x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
Yaf rv ->Q z /\G z) ->
evaluate(before_mark YbU(Yh f0),h)=(r,pre) ->YaU r ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Init Wr Run Flow.
destruct(Yayv h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>Extra x /\YaUC G x).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap & _ & Above) ((L & High) & Snap);split.
- split;[exact(YzH cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- exact(YbXs G x y Heap Snap). }
assert(Inv:((Ykc h pre bs tx msg fence first ev rec a /\Tracked pre) /\Yab pre ev /\Y7 pre) /\
record_words h pre rec).
{ refine(Ya68 h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch & Ext & Snap) & BG) & Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec) (YbdK G Keep _ Snap)Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M Visit).
assert(Mz:mapped z)by exact(YP _ _ _ _ Body Mx).
exact(conj(conj(conj Wz(conj ExtZ(Yajk G z Mz Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yajk G h M Init)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj(YbdK G Keep _ Snap)Word))).
intros q[[(i & I & ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Registered.
End QdIe.

Module QcMK.
Import QdIe QR9 Qbu Qxq Qadc Q7M Qax.
Import QdM.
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
Import alignment.
Import Parameters.
Import QT Qkb QeJ Qan QaK QbV Qcc Qgx QbQ QaD QaV QQ QbZ QjR QbS Qab Qai QcO Qao QJ Qac QaeV QKD Qiv QkZ Qaa QG Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QbK1 QaEM Qbr Qb8 QpV Qap QN QY.
Section TrackCache.
Context(cacheTag:Ygv).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YkD3(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
mapped start ->lower<=clock t ->(op=241 \/op=242) ->
evaluate(Yh f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yaw h ev rec ->
Yab h ev ->Y7 h ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
(f=strlit "get_account" ->QR9.sender_site site=true) ->
reached(before_mark YbU(Yh f0))h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YkD0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result ltac:(tauto) (path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here Sender x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgN YbU _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' & Path & Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }

destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(YeY1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
assert(Wm:Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive Visit)as No.
subst f;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
assert(Options:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Wm as[W|W];[apply Ymf in W;cbn[YhZ List.map List.In]in W;clear -W Ne;intuition congruence|tauto]. }
exact(Wr site f args x p ls rt rv z Options Sender Visit Here(Yn _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcMK.

Module QbxF.
Import QdM.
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
Import alignment.
Import Parameters.
Import QT Qkb QeJ Qan QaK QbV Qcc Qgx QbQ QaD QaV QQ QbZ QjR QbS Qab Qai QcO Qao QJ Qac QaeV QKD Qiv QkZ Qaa QG Qad Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QbK1 QaEM Qbr Qb8 QpV Qap QN QY.
Section TrackCache.
Context(cacheTag:Ygv).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YkEg(start s h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
cell dir floor packet bytes owns sel lower:
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
mapped start ->lower<=clock t ->(op=244 \/op=250) ->
evaluate(Yh f0,h)=(r,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yaw h ev rec ->
Yab h ev ->Y7 h ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let Q:=YS0 cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(YdN(Yh f0))h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
Q x ->G x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z /\G z) ->
forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros f0 Site Hit M Time Op Run Before After Fr Gap St Buf Arena Layout G Owned Room Seed Init Q Wr pre result E Fl.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YkEc cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X G
(YaDg bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room)
f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap St Before After Buf Arena Seed Init _ E Fl).
intros site f args Name Here x p ls rt rv z Visit Ix Reg Enter Body Good.
destruct(YgN Yhe _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' & Path & Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ymf in Name;cbn[YhZ List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
-
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
destruct(YeY1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room cacheTag start x z h ev rec ws kb X site' args p ls rt rv
(proj1 M) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix)as(B & Fwd);exact(conj B(Fwd Reg)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(Yn _ _ _ _ _ _ Hit At)
Ix Reg Enter Body Good(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QbxF.

Module QbxG.
Import Qas Qqa QgW Qe0.
Import Qad.
Import QaJp.
Import QccI Qbe6 Qmk QmO QaCS QcU QcC QaRR Qcf QsK QJt Qbgi QaxV Qew Qah QbM QbC Qap.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanJ Qcj QY QT Qpd QU Qadb QSQ Qawv Qb8 QcK QaK QZ Qap QaE QaV QsK Qkl QQ QjR Qamd Qab Qbq Qao QJ Qac QbW QkZ QaG QnA QN Qaq Qar Qy8 Qam QKi QbTl QS2 Qjh Qaw.
Import Qb4b QUK QarY QaR Qb9 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Import QcHu QcwZ QaCK QaEM Qcma QaG Qcd QOR QX0 QaA Qaq Qh5.
Import lemmas.
Section Warm.
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Local Abbreviation G:=(YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel).
Lemma YgKf(x z:S)ev rec args p ls rt r:
let builder:=BuilderKeyBuffer buf in
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len,sel b len ->owns b len) ->
mapped x ->YG ev ->
YfD x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YEg(set_locals ls(dec_clock x))ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
G x ->G z.
Proof.
intros builder Bs Tx Fence Incl Mx Fr Px Rel0 Enter Run Flow((Reg & Links0) & Rx).
destruct Rel0 as(addr & Key & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y0x y z ex(proj1 Mx)Run). }
pose proof(Ynw x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct Py as(_ & _ & (Act & _) & _ & a & b & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).


assert(WQ:YbA1 a hp addr).
{ destruct Rel as(h & P & K).
pose proof(Yc7 y hp h Hp P)as E;subst h.
destruct(Yfia y hp ev a b Rows')as(Tab & Ord & Cap).
rewrite Ord,Cap,Tab,w2n_n2w,N.mod_small in K.
- left;now rewrite Bytes.
- pose proof(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & End & _).
pose proof(w2n_lt hp);lia. }
pose proof(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl
(conj Reg(conj Links0(YMX x dir _ _ sel owns Incl Rx))))as Init.
destruct(YbAW y z ev a addr v Fr Mx Act S168 Key Run)
as[Same|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z Same Init)as(A & B & _).
exact(conj(conj A B)(Ym8 _ _ _ _ x z Same Rx)).
- destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y entry Start Init)as(A & B & C).
assert(Me:mapped entry).
{ split;[exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx))|exact(eq_trans(f_equal(@memaddrs 64 _)Start)(proj2 Mx))]. }
assert(Slot:Yj entry msg 152=Word(Yv a))by(rewrite <-S152;exact(f_equal(fun x=>Yj x msg 152)Start)).
assert(He:Yo entry hp)by(unfold Yo;rewrite(f_equal(@globals 64 _)Start:globals entry=globals y);exact Hp).
pose proof(Yhs y entry hp a(f_equal(@memory 64 _)Start) (f_equal(@memaddrs 64 _)Start) (f_equal(@be 64 _)Start)Row)as Re.
pose proof(YdRa entry fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns
a hp addr _ ret Bs Tx Fence Me A B C(or_introl Slot)Re He WQ T K V SetCall)as Post.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az & Bz & _).
refine(conj(conj Az Bz)_).
destruct(YaSE entry fin bs tx msg fence first a hp addr _ ret owns Bs Tx Fence
Me(proj1 A) (or_introl Slot)Re He WQ T K V SetCall)as(_ & W & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YLf dir tx(w2n arr+128)sel y z Mx(Ym8 _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+ intros q H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Y9X(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))
ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top & Pt & _ & Grow & _).
exists top;auto.
+ refine(Yao(strlit "bal_accounts")YgW _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ refine(Yao(Yae false)YgW _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+ intros q len O _ _ u Cell.
rewrite(f_equal(@memory 64 _)End:memory z=memory fin), (W q len u(Incl q len O)Cell).
exact(f_equal(fun t=>memory t u)Start).
Qed.
End Warm.
End QbxG.

Module Qc7P.
Import Qet.
Import QcMK.
Import Qkh Q7M QyJ QeD Qb9 QR9 Qas Qxq Qcj QY QT Qkb Qax QeJ Qan QaK QZ QbV QCX Qcc Qbu Qgx QbQ QaD QaV Qte QWe QpV QQ QbZ QjR QbS Qab Q5G Q2s Qadc Qai Qao QJ Qbv Qac Qag QaeV Qad8 Qahv Q9Z QKD Qiv Qaa QaG QN QG Qad QS2 Qjh Qaw Qae.
Import Qaj Qab6 Qcn Qaz.
Import QbxF QaEM QbxG QafD Qbr.
Import QdM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qalb Qatm Qb9 QUK QauI QH1 Qas QanJ Qcj QY QT Qpd QayC QXl Qadb QSQ Qawv Qb8 QeJ Qan QaK QZ Qap QbV QCX Qcc Qgx QbQ QaD Qask QaV Qte QWe QpV QQ QbZ QjR QbS QEI Qamd Qab Qai QcO Qan0 Qao QJ Qac Qag Qad8 Qbn0 QKD Qa3j QbiA Qiv QkZ Qaa QaG QN QG Qad Qy8 QKi QS2 Qact Qjh Qaw Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Lemma YkD1 input ctxt s0 k lower(s u h t:S)op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yan=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
Yab s ev ->Y7 h ->Y7 s ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->(forall b len,sel b len ->owns b len) ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let G:=YCS bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in
owns packet bytes ->w2n msg+176<=w2n packet ->Layout h ->G h ->
let builder:=BuilderKeyBuffer buf in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
(forall site f args x p ls rt rv z,
(f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(f=strlit "get_account" ->sender_site site=true) ->
reached(Yey op)h site x ->YJ site f args ->
reached Yz s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->G x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->
Yb1 x z bs tx msg fence first /\Layout z /\G z) ->
forall pre result,evaluate(Yey op,h)=(result,pre) ->YaU result ->
rjbL h ev rec pre /\Layout pre /\G pre /\Yj pre ev 88=Yj h ev 88.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Before After Work KeyGap Ms Fr Gap Ex Buf Ah Arena Bs Tx Fence Incl Layout G Owned Room Seed Init builder RM Lay Links W1 W2 Targ Wr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(YPA input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YkD3 cacheTag start s h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel lower
Site Hit M(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Body Run))Op Run Before After Fr Gap
(Yei s h ev rec(f_equal(@Yx _)Eq)Ex) (Yej s h ev(f_equal(@Yx _)Eq)Buf)Ah Owned Room Seed Init _).
intros site f args x p ls rt rv z Ty Sender At Here Reach Ix Reg Enter Eval Good Lz.
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:YlM h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(YsK s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YcuU s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup & Key).
split.
2:{ exact(YgKf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel x z ev rec args p ls rt rv
Bs Tx Fence Incl(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Reg). }
destruct Setup as(_ & _ & _ & _ & R).
exact(Yfyb cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
assert(Wm:Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Ty as[->|[->|[->|[->|A]]]];try(left;vm_compute;reflexivity);tauto. }
assert(Ne:f<>strlit "extend_memory")by(clear -Ty;intuition congruence).
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YagZ x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:Yb1 x z bs tx msg fence first /\Layout z /\G z).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(YpL h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Reg Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YUB f W Ne Nw).
- intro Kind.
refine(Yaai input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Qc7P.

Module QbK2.
Import QaO Qam.
Import QfR QfY.
Import HostMemory.
Import Qa9y QZ QY.
Import Qae QccL QbZs.
Import Qu5.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QajF QaA Qas QT QU QafO QbC Qan Qaj QaV QQ Q9P Qab Qai Qdp Qao QJ Qub QbnZ QY4 QcU QhK Qaa QaR QN QG Qbo QdZ QcC.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import Q8O QavA.
Import QcMI QaCS QNr QN1 QRr QaG Qbf Qb9 Qn5 QKg QdV QaB Qip Qcp QaT Qac QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation tail:=(Ymp opt).
Import QbD9 Qc7M QoD Qc2 Qe4 QbL Qi7 Qgh QbN Qau QrB QAv QbM.
Import extra.
Import finite_map.
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Local Abbreviation cross:=(YsO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).

Theorem YgJK input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n msg+176<=w2n packet ->
Yex8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start lower.
Proof.
intros D start U P Nib Sp Pl Floor Arr Room s t ret key(out & Init & Path)Run Time Addr Phase Block R.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose proof Run as Whole.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Tm:G mid).
{ refine(YkDE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover
input ctxt s0 k lower en mid key value D U P Nib Sp Pl Floor Arr _ Get _ _
(YJd true s en tx key eq_refl Phase)(YCK s en bs key eq_refl Block)(cross s en eq_refl R)).
- exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Read)).
- exact(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Read Whole Get)).
- cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Addr.
rewrite Addr in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(cross mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(cross u t(eq_trans Frame(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & wm & Ptr & Align & High & L1 & L2 & L3 & L4 & L5 & _).
destruct(QrB.returning_empty_account_heap_frame start b u hp Map(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High ltac:(lia)Empty)as(next & Alloc & Keys).
split.
- refine(YgJ b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next
(path_mapped _ _ _ _ Ms At)Reg(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Alloc _ _);apply Keys;cbn;tauto.
- exact(YsY b u bs tx msg fence first owns hp next(proj1 Reg)Alloc Links).
Qed.
End Lookup.
End QbK2.
