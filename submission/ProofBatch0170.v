From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0014 ProofBatch0015 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0001 ProofBatch0052 ProofBatch0016 ProofBatch0070 ProofBatch0023 ProofBatch0042 ProofBatch0039 ProofBatch0047 ProofBatch0154 ProofBatch0007 ProofBatch0003 ProofBatch0008 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0019 ProofBatch0020 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0068 ProofBatch0119 ProofBatch0151 ProofBatch0155 ProofBatch0160 ProofBatch0159 ProofBatch0162 ProofBatch0010 ProofBatch0011 ProofBatch0017 ProofBatch0028 ProofBatch0038 ProofBatch0075 ProofBatch0072 ProofBatch0156 ProofBatch0126 ProofBatch0128 ProofBatch0102 ProofBatch0084 ProofBatch0096 ProofBatch0099 ProofBatch0093 ProofBatch0095 ProofBatch0080 ProofBatch0103 ProofBatch0094 ProofBatch0054 ProofBatch0088 ProofBatch0121 ProofBatch0062 ProofBatch0045 ProofBatch0065 ProofBatch0124 ProofBatch0091 ProofBatch0046 ProofBatch0056 ProofBatch0049 ProofBatch0073 ProofBatch0026 ProofBatch0061 ProofBatch0064 ProofBatch0146 ProofBatch0051 ProofBatch0055 ProofBatch0097 ProofBatch0036 ProofBatch0157 ProofBatch0139 ProofBatch0059 ProofBatch0132 ProofBatch0033 ProofBatch0138 ProofBatch0069 ProofBatch0067 ProofBatch0152 ProofBatch0137 ProofBatch0053 ProofBatch0090 ProofBatch0057 ProofBatch0145 ProofBatch0129 ProofBatch0166 ProofBatch0063 ProofBatch0158 ProofBatch0167 ProofBatch0163 ProofBatch0037 ProofBatch0117 ProofBatch0060 ProofBatch0076 ProofBatch0078 ProofBatch0118 ProofBatch0125 ProofBatch0120 ProofBatch0116 ProofBatch0111 ProofBatch0131 ProofBatch0079 ProofBatch0112 ProofBatch0141 ProofBatch0106 ProofBatch0077 ProofBatch0027 ProofBatch0029 ProofBatch0050 ProofBatch0025 ProofBatch0136 ProofBatch0114 ProofBatch0133 ProofBatch0140 ProofBatch0142 ProofBatch0144 ProofBatch0149 ProofBatch0081 ProofBatch0082 ProofBatch0089 ProofBatch0104 ProofBatch0147 ProofBatch0032 ProofBatch0169 ProofBatch0083 ProofBatch0161 ProofBatch0066 ProofBatch0092 ProofBatch0123 ProofBatch0105 ProofBatch0100 ProofBatch0058 ProofBatch0122 ProofBatch0086 ProofBatch0134 ProofBatch0031 ProofBatch0101 ProofBatch0074 ProofBatch0107 ProofBatch0071 ProofBatch0098 ProofBatch0165 ProofBatch0168 ProofBatch0130 ProofBatch0127.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Lia Relations ZArith List FunctionalExtensionality Classical_Prop.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module Qce8.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 Qt9 QuR QJ9 Q6k Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn QwZ.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Open Scope N_scope.
Import Q0K QUg QuR QczC QaaI QbL1 QKF Qt9 Q6k.
Import QadK Qbvn.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
 

Import Qabn Q6Y QwZ Qnj QCU.
Definition YdxC:N:=12084783354616.
Lemma YiWE:YcRV(YaZ Ycn9) "recover_authority" YdxC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@Ycm F YI(Yh guestFn_recover_authority)YdxC.
Proof.
refine(Ycl8 Ycn9 "recover_authority" _ _ _ ltac:(vm_compute;reflexivity)YiWE).
unfold Ycn9;apply sink_sound;[exact(Yg69 F)|].
apply List.Forall_app;exact(conj(Yf3Z F)(Y0n F)).
Qed.
Definition Yewq:=(Yae9 Yrg) |+ (strlit "recover_authority",YdxC).
Definition Yf3X:N:=3132472433735148822218.
Print Yf3X.
Lemma marked_checked:Yg1(low_rate Ycr1 Yewq)Yf3X=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:Yg1(low_rate C Yewq)n=true ->Ya9G ->
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C Yewq _ n(YhP _ _ Q)s(reached_root _ _)).
refine(QuR.put_given _ _ _(strlit "recover_authority",YdxC) (YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm))_).
refine(YhB _ _ "recover_authority" _ _ _(Yfu _ _ _ _(grant_work _)));vm_compute;reflexivity.
Qed.
End Qce8.

Module Qce9.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa2v QbIw QbVr Qa0F QOT QiJ.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych tx_rate Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7)economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga tx_rate s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qce9.

Module QdXr.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa2v QbIw Qdd1 QcQj QOT QiJ.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych tx_rate Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7)economical_rate))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga tx_rate s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
apply(YPG witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YoE _ _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End QdXr.

Module QdgV.
Import QZj QaFJ Qv1 QdM QNS.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Import QJ QJp QJY Qd7 Qc5 Q50 Qwy QQU Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaM QanS QQ Qat Qab Qfb Qac Qaf QJ Qbs Qaa Qad Qbo Qam Qav QbU Qae.
Import QN.

Import QPl QaP.
Import QU QZ QdS QSn QMg QaQn QawJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import QnK QbsU Qbhf Qbqq Q6y Q86 Qa8 Qcn QjH.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbQM QaXn Qbvi Qbvh QbcK Qabm.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QadJ Qadq Qcd7 QbVj QbQO QbQN Q0i QZ7 Qa3 Qai5 QafV Qaga QbLV QbsV Q7y.
Import lemmas.

Import Qao QaeC QbY Qan QOp Qag.
Import Qau.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y2h bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname * struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yex caller.
Hypothesis Work:Yba start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YazQ O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u /\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:
reached YbZ caller q x ->lreach Yex caller q x ->CreditInv x ->
YJ q(strlit "create_ether")args ->sender_args args=true ->
QJ.entry_call x(strlit "create_ether")args b ls rt ->
let en:=set_locals ls(dec_clock x)in
b=credit /\YyB start caller credit en /\mapped en /\amount_shaped en /\
exists key,Ya en(strlit "addr")key /\Pay key en.
Proof.
intros A Lex(Inv & Live)Here Good En u.
destruct(QadJ.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q & key & K & Addr).
pose proof(YbQ _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Lex)))as C.
destruct(YbPS input ctxt s0 k false x args b ls rt D C En At)as(-> & Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YN7 O item bs arr tx msg(YAD bo rcs j).
Hypothesis Scratch:YbY caller Yc3 Yc2 YF.
Lemma credit_first(x y:S):reached YbZ caller sender_credit x ->lreach Yex caller sender_credit x ->
CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QOp.sender_operand;YaUw "gra"]).
destruct(Yaxl(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_ & b & ls & rt & v & t & En & Ev & ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> & At & M & Sh & key & Addr & Live).
split.
- exact(YazP O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yad _ _ _ D)Rc Scratch
(fun u a rv w R Qu Au Ku E=>YbvD O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)
be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yb5O create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yckn input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_ & _ & L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yex caller q x ->
YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YVw ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I & J);split.
- exact(Yap8 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc)
(conj(Yaqa O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A & Inv & Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_ & <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> & At & M & Sh & key & Addr & Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx.
Import QaIb.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Import words.
Import Qgg Qa7N.
Import QbsS QbsT QaXr Qbmr Qbd0 Qcl.
Import finite_map.
Import Q7y QaR QbiU QbsP Qa8 QU.
Import Qb0y Qbad QaOk Qta QY Qac.
Import words.

Import QcnS Q0K Qb6D Qa6.
Import Qczk Qb6E.
Import QaBO QcRl QbsV QcnR QbLV Qczh Q0k QC8.

Import QcAy Qafy Q50 Qcr.
Definition erase_mark(p:prog 64):=Yst p(Yh guestFn_clear_account_preserving_balance).
Definition YfUE(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition YeSd(f:mlstring):=negb(bool_decide(f=YQ9 true)).
Example via_tx:forallb(Yxh[strlit "process_transaction"]erase_mark YeSd)(functions guestAst)=true /\
excludes_site erase_mark YeSd QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaE erase_mark YfUE)(functions guestAst)=true /\
forallb(fun q=>negb(erase_mark q))(Qcr.subs Yar)=true /\
forallb(fun f=>YfUE f ||bool_decide(f=YQ9 true))(Qcr.callees Yar)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yjvd:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yh guestFn_clear_account_preserving_balance)e).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh Ygj5)).
intros input ctxt s0 k(Facts & Work)e Path.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(Yw1[strlit "process_transaction"]erase_mark YeSd(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(Qc5.YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qaud.Y1v x _ args b ls rt Yar Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed & No & Calls).
destruct(YajC _ _ _ _ Inside)as[L|(a & z & g & xs & p & ys & sh & L & H & Ent & Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qcr.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YI6 _ _ _ _(Qcr.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+ pose proof(YcV _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(Yeh _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaT _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+ apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(Yn _ _ _ _ _ _ Rest R)).
Qed.
End QdgV.

Module QdXs.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau Qay QaH Qtt Qaf Qao Qaw QhL.

Import Qb0s QbkA Qb6G Qa1w QbsO Q0K.
Import Qt9 QmQ QjV Qgi Qgl QhM QkJ Qqf QnC QaVJ QbB QpJ Qbd QaP QaU Qch Qbi QU QaPE QaT8 QiJ QdG Qts Qh4 QzC QvI Qab.

Import QcnV Qczr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbsW Qad0.

Import QdgV Q0Z QaBO QuR Qml QLl.
Import ListNotations.
Local Abbreviation Erase:=(Yh guestFn_clear_account_preserving_balance).
Local Abbreviation Commit:=(Yh guestFn_modify_state_commit).
Definition ds:=((strlit "destroy_storage",Yqd)::YoU).
Local Abbreviation Destroy:=(Yh guestFn_destroy_account).
Definition dp:N:=Eval vm_compute in match Yl0(Yh7 ds)2 Destroy with Some n=>n|None=>0 end.
Definition ads:=((strlit "destroy_account",dp)::ds).
Definition cp:N:=Eval vm_compute in match Yl0(Yh7 ads)2 Commit with Some n=>n|None=>0 end.
Definition cs:=((strlit "modify_state_commit",cp)::ads).
Definition ep:N:=Eval vm_compute in match Yl0(Yh7 cs)2 Erase with Some n=>n|None=>0 end.
Definition es:=((strlit "clear_account_preserving_balance",ep)::YoU).
Definition live_row:N:=Eval vm_compute in match YKK[] (Yh7 es)deletion_row with Some n=>n|None=>0 end.
Print cp. Print ep. Print live_row.
Lemma Yjvy {F} root(start:state 64 F):
List.Forall(Ycg root start)YoU ->
(forall e,reached root start Erase e ->cheap_destroys Erase e) ->
Ycj root start deletion_row live_row.
Proof.
intros L A.
assert(E:Ycj root start Erase ep).
{ intros s r t k At M Ev Nt W.
assert(S:List.Forall(Ycg Erase s)YoU).
{ rewrite List.Forall_forall;intros x I ps p sh Decl u o v h R.
exact(proj1(List.Forall_forall _ _)L x I ps p sh Decl u o v h(Yn _ _ _ _ _ _ At R)). }
assert(D:List.Forall(Ycg Erase s)ds).
{ constructor;[|exact S]. refine(YhB _ _ "destroy_storage" YDV Yqd _ _).
- vm_compute;reflexivity.
- intros u o v h R _;exact(A s At u R o v h). }
assert(B:List.Forall(Ycg Erase s)ads).
{ constructor;[|exact D]. refine(YhB _ _ "destroy_account" Destroy dp _ _).
- vm_compute;reflexivity.
- refine(YQU _ _ _ 2(YIu _ _ _ D)_ _ _);vm_compute;reflexivity. }
assert(C:List.Forall(Ycg Erase s)cs).
{ constructor;[|exact B]. refine(YhB _ _ "modify_state_commit" Commit cp _ _).
- vm_compute;reflexivity.
- refine(YQU _ _ _ 2(YIu _ _ _ B)_ _ _);vm_compute;reflexivity. }
refine(YQU _ _ _ 2(YIu _ _ _ C)Erase ep _ s r t k(reached_root _ _)M Ev Nt W);vm_compute;reflexivity. }
assert(G:List.Forall(Ycg root start)es).
{ constructor;[|exact L]. refine(YhB _ _ "clear_account_preserving_balance" Erase ep _ E);vm_compute;reflexivity. }
refine(YNd root start[]_(YIu _ _ _ G) (List.Forall_nil _)_ _ _);vm_compute;reflexivity.
Qed.
End QdXs.

Module Qcfa.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau Qay QaH Qtt Qaf Qao Qaw QhL.

Import Qb0s QbkA Qb6G Qa1w QbsO Q0K.
Import Qt9 QmQ QjV Qgi Qgl QhM QkJ Qqf QnC QaVJ QbB QpJ Qbd QaP QaU Qch Qbi QU QaPE QaT8 QiJ QdG Qts Qh4 QzC QvI Qab.

Import QcnV Qczr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbsW Qad0.
Import QdXr QdXs QdgV.
Definition YrH:N:=90000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YaqM)deletion_row(Ya3U item_price)live_row YamD.
Lemma del_paid_is:paid_scan(below(strlit "i")YaqM)deletion_row(Ya3U item_price)live_row YamD=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>Ych YrH QG.entry_call(set_clock k s0)Qa1w.Y7D del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YbFu(set_clock k s0)YamD))by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YbEI A B) (YaI _ _ Dels Yjvd)))).
intros input ctxt s0 k(Facts & (L & _) & Count & Live);unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(YIu QG.entry_call(set_clock k s0)YoU L)as E.
rewrite <-del_paid_is;refine(Yem6 _ M YrH item_price live_row YamD _ _ Count _ _).
- vm_compute;reflexivity.
- vm_compute;discriminate.
- destruct item_decl as(ps & rt & D);exact(E _ ps Ybth rt item_price D YeCf).
- exact(Yjvy _ _ L Live).
Qed.
End Qcfa.

Module QbRg.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf Q5l QbkD QbdZ Qbhe.
Open Scope N_scope.
Import Qa2v QbIw QOT QiJ.
Import Qa0F QaOU Qbbw QbkJ QbQ9 Qbov.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition fixed_builder:N:=Eval vm_compute in YL3 scan_base.
Lemma builder_add d:YL3(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YL3 scan_base);unfold YL3.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych Ydk7 Yar sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YccS Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7) (YaI _ _ economical_rate YicO)))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga Ydk7 s Yro(fixed_builder+scan_byte*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-builder_add;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta Ydk7 sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG witness_rate Ydk7 x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(Yn _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 


End Facts.
Print fixed_builder.
Print scan_base.
End QbRg.

Module QcA1.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
 
Theorem YhBm {F}(s u:state 64 F)keys n:
Ya s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->
mapped s ->Yo s keys ->2701132496<=w2n keys ->w2n keys<=w2n Yy ->
child_run YA2 s YdCt u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(YoS _ _ _ _ _ _ _ _ s u Yjnd(proj1 M)Edge)as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as <-.
destruct(YDM _ _ _ _ V)as(p & r & Prod & Eight & ->).
cbn[eval]in Eight;injection Eight as <-.
cbn[eval extra.OPT_MMAP]in Prod;rewrite Nk in Prod;injection Prod as <-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite <-(n2w_w2n n)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st z _ ret(proj1 M)eq_refl Call)as(h & Ptr & Space & Lim & -> & Mem & G)end.
change(Yo s h)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n Yy)with 2952790016 in Lim;lia.
Qed.
End QcA1.

Module QdgW.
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

Import Qarf QasX QadV QamM.
Import QatC Qamq Qav.
Import QasY QasZ QasB Qan4 QarT.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR QpZ Qly QQn QL1.
Import QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame Qcx.
Import Qasj QasC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfy "price")YeW(YdF false)=Some YfP /\
spine_slot YeW(strlit "tx")(YdF false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem YimJ input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
YcPv e bs pl rows n bo arr /\YpD e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
Y06 e /\exists decoded ts,Ya en(strlit "tx")decoded /\Ya e(strlit "tx")decoded /\
Yo en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(Yagx e decoded(fun key=>w2n YF<=w2n key) /\Ya3B e decoded ts) /\2701132496<=w2n decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path(proj1 environment_path_slots))as(p & Head & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Ydx1 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(YdF false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YeSY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=Yc5 bo arr) ->
Ymy(Yb79 bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGb e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yeq8 e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(Yd8t e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc5 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YA,Yc5;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yeq5 start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next & ef & esp & Ep & Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|change(2701132496<=w2n bs)in Sponge;lia].
exact(YdRm en e decoded hp next ef esp _(YeTr start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QdgW.

Module QcA2.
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
Import QaB Qax3 Qaxy Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qcx Qms Qaok QY QiK QNW Qa8.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qzg QUw Qap8 Qarh QeW.
Import QZE Qcx.
Import QCA.
Import Q7x QaQF QaQE QasC QaeD QWj QaaC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdgW QaZp.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QaN QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b QSN Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 Qcx QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt QOe Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Definition YemM {F}(u:state 64 F) := exists m,
Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,2701132496<=w2n tx /\YanQ u tx /\Yj u tx 216=panSem.Word(n2w m)).
Theorem YimI input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Ynu start(cut+1) ->Ygd start(cut+1) ->YhD start(cut+1) ->
reached QG.entry_call start Yop u ->cut+1<=clock u ->Yo u array ->YemM u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
destruct(Yea3 start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(Ya0U input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(YNz start init0 M Seen)as(b3 & At & ToLoop).
pose proof(YfZ start b b3(proj1 M)Rb At)as <-.
pose proof(YaH _ _ _ _ ToEn).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(Yew0 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N)Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(YimJ input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor).
assert(Re:reached QG.entry_call start Yeo e).
{ eapply Yn;[exact Ren|rewrite Ya02;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YcHo start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;exact(conj Floor(conj(proj1 Ku)Field)).
Qed.
End QcA2.

Module QcA3.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.

Import Q0w QaHR.
Lemma YimY {F}(s:state 64 F)tx hp n:
2701132496<=w2n tx -> YanQ s tx ->
Yj s tx 216=panSem.Word(n2w n) -> Yo s hp ->
w2n hp+(n+1)*8<=2952790016 -> n<=7864300.
Proof.
intros Low(p & c & ws & _ & H & _ & _ & _ & (a & f & sp & (A & _) & _ & _ & Top) & Bot)N Hptr Fit.
unfold Yo in Hptr;rewrite Hptr in A;injection A as <-.
rewrite N in H;injection H as <-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold YkF in Bot,Top,BaseP.
rewrite <-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16)mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases(w2n p+16)18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound(w2n p+16)18446744073709551616 1 ltac:(discriminate)ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16)mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216)mod 18446744073709551616+8<=w2n hp)in Top.
destruct(N.lt_ge_cases(w2n p+188743216)18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End QcA3.

Module QdgX.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import Q0w Qb75 QadN.
Lemma YkNV {F} (s t:state 64 F)ret n r ws:
Ya s nkey n ->Ya s recipient r ->Ya s YaeI(n2w(YarR ws)) ->
evaluate(Yet8,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YarR ws)*16+(12000+w2n r)))].
Proof.
intros Nn R Tok E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & A & B & _).
cbn[eval OPT_MMAP]in A;change(eval s(loc "data_n")=Some(ValWord n))in Nn.
change(FLOOKUP(locals s)(strlit "data_n")=Some(ValWord n))in Nn;rewrite Nn in A;injection A as <-.
destruct(returned_decl _ _ _ _ _ _ _ B)as(y & z & C & D & _).
cbn[eval OPT_MMAP set_var set_locals locals]in C;rewrite !FLOOKUP_UPDATE in C.
unfold Ya,YaeI in Tok;rewrite Tok in C;injection C as <-.
lazymatch type of D with evaluate(_,?st)=_=>set(base:=st)in * end.
assert(Rec:Ya base recipient r)by(unfold base,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact R).
assert(Total:Ya base(strlit "total_floor_tokens") ((n*n2w 4)+n2w(YarR ws))%w).
{ unfold base,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yjif base z ret r _ Rec Total D)as H.
destruct H as(v & ->);exists v;f_equal.
rewrite <-(n2w_w2n n)at 1;rewrite <-(n2w_w2n r)at 1.
repeat rewrite(proj1 WORD_ADD_0);repeat first[rewrite word_mul_n2w|rewrite word_add_n2w].
replace(w2n n*4)with(4*w2n n)by lia;reflexivity.
Qed.

Lemma Yjr8 {F} (s t charge:state 64 F)ret:
eval s(YGR 0)=Some(ValWord(n2w 0)) ->
evaluate(YaYQ,s)=(Some(panSem.Return ret),t) ->
caller_path fee_mark YbT3 charge YaYQ s ->
Ya charge YaeI(n2w 0).
Proof.
intros Tag E Path;rewrite access_segment_shape in E,Path.
destruct(returned_decl _ _ _ _ _ _ _ E)as(a & end_ & [= <-] & A & _).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b & z & [= <-] & B & _).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Fields:forall off,eval start(YGR off)=eval s(YGR off)).
{ apply YcAe;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(SkipBranch:evaluate(If Yccy Ycct Skip,start)=(None,start)).
{ rewrite evaluate_eqn;cbn[evaluate_body Yccy eval];fold(eval start(YGR 0));rewrite Fields,Tag.
change(evaluate(Skip,start)=(None,start));rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,SkipBranch in B.
destruct(YaB YcHC _ _ _ _ eq_refl B)as(after & Pay & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & final & [= <-] & End & _).
lazymatch type of End with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:caller_path fee_mark YbT3 entry
(Dec access_key One(Const(n2w 0))(Dec YaeI One(Const(n2w 0))
(Seq(If Yccy Ycct Skip)(Seq YcHC YfrV))))s).
{ unfold start in *;unfold entry;eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact SkipBranch|];eapply after_seq;[reflexivity|exact Pay|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity. }
rewrite <-(YdlM _ _ _ _ _ Enter _ Path).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(locals after)YaeI=Some(ValWord(n2w 0))).
rewrite(QaP.Ybl YaeI YcHC eq_refl _ _ _ Pay Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem Yjih {F} (s t:state 64 F)ret:
mapped s ->evaluate(YaOR,s)=(Some(panSem.Return ret),t) ->
exists ws n r v,YcDm s ws /\ (eval s(YGR 0)=Some(ValWord(n2w 0)) -> ws=[]) /\ n<=Yj2 1 /\r<=12000 /\
ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*n+YarR ws)*16+(12000+r)))].
Proof.
intros M E;destruct(YhT2 _ _ _ M E)as(a & z & n & d & r & i & R & Seg & TxA & Ma & Prices).
destruct(YgP _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge & last & Path & Rc & Slots & Work).
assert(Ma':mapped a)by(split;[rewrite(YlG _ _ _ _ R);apply M|rewrite(YbN _ _ _ _ R);apply M]).
destruct(YhtV a z ret Ma' Seg)as(ws & q & fin & Receipt & Qpath & _ & _ & _ & Tok).
pose proof(YdlM _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YcDm a widths /\ (eval a(YGR 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge YaeI(n2w(YarR widths))).
{ destruct(classical_dec(eval a(YGR 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(Yjr8 a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws & Receipt & Chose & Tok).
destruct(YaB YcHZ Yet8 charge last ret eq_refl Work)as(mid & B & Tail).
destruct Prices as(Nn & _ & Rec & _ & Size & _ & Cap & _).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaP.Ybl nkey YcHZ eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaP.Ybl recipient YcHZ eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid YaeI(n2w(YarR ws)))by(unfold Ya;rewrite(QaP.Ybl YaeI YcHZ eq_refl _ _ _ B Logic.I);exact Tok).
destruct(YkNV mid _ ret n r ws Nmid Rmid Tmid Tail)as(v & Value).

assert(Fa:forall off,eval a(YGR off)=eval s(YGR off))by(apply YcAe;[exact TxA|exact Ma|exact(YbN _ _ _ _ R)]).
exists ws,(w2n n),(w2n r),v;split;[|split;[rewrite <-(Fa 0);exact Chose|auto]].
unfold YcDm in *;destruct Receipt as[(-> & Tag)|(p & k & Addr & Nrows & Rows)].
- left;rewrite <-Fa;auto.
- right;exists p,k;rewrite <-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite <-Mem;exact Rows.
Qed.
End QdgX.

Module QdXt.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import Q0w Qb75.
Import QdgX Q38 Q53 QY Qm6 QadN Q6m.

Theorem Yhyy {F} (s t:state 64 F)tx ret p count widths:
Ya s(strlit "tx")tx -> mapped s -> evaluate(Yfg3,s)=(Some(panSem.Return ret),t) ->
eval s(YGR 0)<>Some(ValWord(n2w 0)) ->
Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros Tx M Run Tag Base Num Len Keys Stored;pose proof(proj1 M)as C.
destruct(Yhmr _ _ _ C Run)as(gas & reg & fl & _ & Val & _ & _ & Limit).

destruct(YAU _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & val & z & endst & Args & L & R & Calc & Cont & Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(YaOR,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yhi4 s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in *.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(Yjih child z val M Calc)as(ws & n & r & v & Receipt & _ & Data & Rec & ->).
pose proof(Ykyc _ _ Receipt)as Rows.
assert(Same:widths=ws).
{ destruct Receipt as[(_ & Zero)|(q & m & Q & NumM & Cells)].
- exfalso;apply Tag;rewrite <-(YcAe child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Zero.
- pose proof(Yd1m _ _ _ _ Local Q)as Bq.
pose proof(Yd1m _ _ _ _ Local NumM)as Bm.
change(Yj s tx 208=panSem.Word q)in Bq;change(Yj s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as <-;rewrite Num in Bm;injection Bm as <-.
eapply YkuR;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws.

destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u & last & _ & Slots & End).
apply Yuw in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as <-;unfold YeBP in Val;injection Val as _ <-.
change(Yj2 1)with 31104957929 in Data;change(Yj2 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec Len.
change(w2n(n2w((4*n+YarR widths)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YarR in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
End QdXt.

Module QcR5.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import Q0w Qb75.
Import QdgX Q38 Q53 QY Qm6 QadN Q6m.

Import QdXt QOe.
Theorem YhYQ {F} mark target(u s:state 64 F)tx p count widths:
mapped s ->Ya s(strlit "tx")tx ->
mark Ybcq=false ->caller_path mark target u Ybcq s ->
eval s(YGR 0)<>Some(ValWord(n2w 0)) ->
Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word count ->
list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros M Tx No Path Tag Base Num Len Keys Stored.
unfold Ybcq in No,Path.
destruct(YQm _ _ _ _ _ _ _ _ _ No Path)as(pc & ls & rt & v & z & (vs & Args & L & _) & Calc & _).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some
([(tx_key,One);(Y2e,One)],(Yfg3,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
pose proof(Yhi4 s _ _ _ _ _ _ _ Args D(proj1 M)L)as Param.
set(child:=set_locals ls(dec_clock s))in *.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
refine(Yhyy child z tx v p count widths Local M Calc _ Base Num Len Keys Stored).
rewrite(YcAe child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Tag.
Qed.
End QcR5.

Module QcR6.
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
Import QG QJ QQ Qn0 QN QT Qab Qaa Qaj Qau QU Q3a Qam Qtm Q3U Q7w QSN Qci Q7h Qbu QOe QaM Q3b QA9 Qkg QRv QaN Qai Qae Qad Q4E Qat Qag Qdq Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").
Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcR5 Qm6 Q0w QY QadN Q38.
Local Abbreviation charge:=(Yfy "intrinsic").
Definition Yf2u {F}(s:state 64 F)tx:=
Yj s tx 0<>panSem.Word(n2w 0) ->
forall p n widths,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->
list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->
12000+1280*w2n n+2048*slots widths<=16777216.
Lemma YhYF:
first_before charge price(YdF false)=Some Ybcq /\
spine_slot price(strlit "tx")Ybcq=true /\
Ylk validation(before_mark price Ybcq)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ykfq {F}(start m p:state 64 F)tx:
mapped start ->reached QG.entry_call start(YdF false)m ->
caller_path price YfP p(YdF false)m ->
Ya p(strlit "tx")tx ->Yf2u p tx.
Proof.
intros M R Path Name Tag a n widths Base Count Len Keys Stored.
destruct YhYF as(First & Slots & Read).
destruct(Yzh charge price _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in *;rewrite(YBr _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfW _ _ _ _ _ Tail)as(last & Before & Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact YcEW).
pose proof(Yf6 _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Yj in Tag,Base,Count;rewrite Mem in Tag,Base,Count,Stored.
refine(YhYQ price YfP p s tx a n widths Ms Tx eq_refl Tail _ Base Count Len Keys Stored).
intro Zero;exact(Tag(Yd1m _ _ _ _ Tx Zero)).
Qed.
End QcR6.

Module Qco3.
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
Import QG QJ QQ Qn0 QN QT Qab Qaa Qaj Qau QU Q3a Qam Qtm Q3U Q7w QSN Qci Q7h Qbu QOe QaM Q3b QA9 Qkg QRv QaN Qai Qae Qad Q4E Qat Qag Qdq Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").
Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcR5 Qm6 Q0w QY QadN Q38.
Import QcR6 QZ QaHR Q53.
Definition priced_rows {F}(s:state 64 F)tx:=
exists a n widths,Yj s tx 208=panSem.Word a /\Yj s tx 216=panSem.Word n /\
list.LENGTH widths=w2n n /\stored_widths(memory s)a 0 widths /\
(Yj s tx 0<>panSem.Word(n2w 0) ->12000+1280*w2n n+2048*slots widths<=16777216).
Lemma price_before {F}(p en:state 64 F)tx hp:
YanQ en tx ->Yo en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
Yf2u p tx ->priced_rows en tx.
Proof.
intros(a & n & widths & Base & Num & Len & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low)H Words Fund.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as <-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact S|]]]].
intros Tag;refine(Fund _ a n widths _ _ Len K _);try(rewrite Header by lia;assumption).
apply(YbAp(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qco3.

Module QdXu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QVE QaZ QJ Qbd.
Import QZW Qc5P Qm6 Q0w Q53.
Import QaY2 Qco3.

Import QZX QaHR Qaw Qae Qad.
Theorem YiT1 {F}(s t:state 64 F)tx records array n be key:
code s=Yi ->Yo s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->
Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->
Y24 s tx records array array n ->
(priced_rows s tx /\Yj s tx 0<>panSem.Word(n2w 0) /\YanQ s tx /\Yj s tx 216=panSem.Word(n2w n)) ->
follows_route(binding_tail::YaL6)Yop s YA2 t ->
exists k,Ya t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source(q & u & [= <-] & Edge & Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n /\slots ws<=8186 /\stored_widths(memory s)records 0 ws /\
forall i,i<n ->w2n(YkF records(n2w i))+8<=w2n array).
{ destruct Source as((p & count & ws & P & Q & Len & Stored & Fund) & Tag & (p2 & c2 & ws2 & P2 & Q2 & _ & _ & _ & (h & fp & sp & (Heap & _) & _ & _ & Range) & _) & Slot).
rewrite P in P2;injection P2 as <-;rewrite Q in Q2;injection Q2 as <-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold Yj in P;rewrite(proj1 Rows)in P;injection P as <-.
rewrite Slot in Q;injection Q as <-;unfold Yo in Hp;rewrite Hp in Heap;injection Heap as <-.
assert(Cast:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws & Len & Max & Widths & Region).
destruct(Ybba s u array n C Hp Fit Nl Small Edge)as(A & Room & Limit & Mem & G & L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(YfHJ u t tx records array(Yaa array(n2w((n+1)*8)))n be key ws);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold Y24 in *;rewrite Mem;destruct Rows as(H & R & All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I)as(B & k & Cell & K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End QdXu.

Module QdXv.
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
Import QG QJ QQ Qn0 QN QT Qab Qaa Qaj Qau QU Q3a Qam Qtm Q3U Q7w QSN Qci Q7h Qbu QOe QaM Q3b QA9 Qkg QRv QaN Qai Qae Qad Q4E Qat Qag Qdq Qan Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfy "sender").
Local Abbreviation price := (Yfy "price").
Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").
Import QcR5 Qm6 Q0w QY QadN Q38.
Import QcR6 QZ QaHR Q53.
Import Qco3.
Lemma YgGn {F}(en p:state 64 F)tx hp:
YanQ en tx ->Yo en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->
priced_rows en tx ->priced_rows p tx.
Proof.
intros(b & m & ws & B & M & L & K & S & (h & fp & sp & Ph & _ & Above & Region) & Low)H Words
(a & n & widths & Base & Num & Len & Rows & Fund).
rewrite Base in B;injection B as <-;rewrite Num in M;injection M as <-.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as <-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[|exact Fund]]]].
apply(YbAp(memory en));[exact Rows|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QdXv.

Module QdXw.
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

Import Qarf QasX QadV QamM.
Import QatC Qamq Qav.
Import QasY QasZ QasB Qan4 QarT.
Import QgA QYv QPk QQL.
Import Qcb.
Import Q5p QasN QagR QpZ Qly QQn QL1.
Import QjX Qae9 Qafk.
Import Qcx.
Import QagZ.
Import QabJ QgF Qbk QaU Qkb QZ3.
Import Qae8 Qaox Q9G QSd Qah QeH Qba QOe Qadx QLu.
Import Qalc Qanm QdZ Qih Qm8 Qb4 QaeQ.
Import QSN.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import Parameters.
Import QMv Qem QbX Qas QG QN QT QJ Qaf QQ Qab Qaa QaW QbN Qad.

Import Qann QLu.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import QadV QakZ Qame Qcx.
Import Qasj QasC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Local Example environment_path_slots:
first_before(Yfy "price")YeW(YdF false)=Some YfP /\
spine_slot YeW(strlit "tx")(YdF false)=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Import QcR6 Qco3 QaTR.
Theorem Yj29 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=YhA first bo arr pl rows n bs ws in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq YeU Ygg)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yar u ->evaluate(Yar,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter) ->
reached QG.entry_call start Yar en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path YeW Yeo e(YdF false)m ->lower<=clock e ->
mapped first ->Ypp start first bo arr ->w2n ws+8<=w2n bs ->
w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
YcPv e bs pl rows n bo arr /\YpD e bs bo arr /\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->
w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
Y06 e /\exists decoded ts,Ya en(strlit "tx")decoded /\Ya e(strlit "tx")decoded /\
Yo en ts /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
(Yagx e decoded(fun key=>w2n YF<=w2n key) /\Ya3B e decoded ts) /\2701132496<=w2n decoded /\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YcH _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Ybe6 _ _ Fresh);pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YbHC start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(Yzh(Yfy "price")YeW _ _ _ _ _ Path(proj1 environment_path_slots))as(p & Head & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Ydx1 input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(Rm:reached QG.entry_call start(YdF false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.Qae8.admission_after_output as(Closed & Allowed & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(Yc9 Yid _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(YeSY input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)
as(Layout & Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h & _ & _ & H & _ & _ & _ & Hroom & _ & Ts & _).
assert(Range:forall b len,(b=bo /\len=Yc5 bo arr) ->
Ymy(Yb79 bs pl rows n bo arr ts log buf decoded)key b len)
by(intros b len I;left;right;exact I).
assert(Gap:YGb e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;
exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yeq8 e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(Yd8t e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc5 bo arr)a(Range _ _(conj eq_refl eq_refl))
ltac:(unfold YA,Yc5;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as <-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbI _ _ _ _ _ Fresh Logic.I)as(vs & pc & ls & rt & v & post & _ & _ & _ & _ & ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)
by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))
ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+ unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yeq5 start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)
as(next & ef & esp & Ep & Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as <-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(YBr _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YdNy start en lower decoded M At Te Input Named)as(_ & Pre & _).
refine(price_before p en decoded hp Pre(proj1 Ap)_(Ykfq start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(YdRm en e decoded hp next ef esp _(YeTr start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End QdXw.

Module QdXx.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu Qdb Qbps QOe QaM Qkg Qbzz Qfo Qt2 Qah QgF Qaa QZ Qbne QEz QZX QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbd QY QPi Qak QaZ Qbz QcJ QdB QbN QJ2 QaHR QcGT.
Import QaTO.

Lemma YiNX {F}(s z:state 64 F)val tx:
Ya s(strlit "tx")tx ->
evaluate(Yh guestFn_tx_has_access_list,s)=(Some(panSem.Return val),z) ->
Yj z tx 0=panSem.Word(n2w 0) ->val=ValWord(n2w 0).
Proof.
intros Name E;unfold guestFn_tx_has_access_list,Yh in E.
rewrite evaluate_eqn in E;cbn[body evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;remember(panLang.Load One(Op Add[Var Local(strlit "tx");panLang.Const(n2w 0)]):exp 64)as arg in E;cbn[eval ValWord]in E.
destruct(eval s arg)as[[[w]| |]|]eqn:R;try discriminate E.
subst arg;destruct(YJV s(strlit "tx")0 w R)as(t & T & Cell).
unfold Ya in Name,T;rewrite Name in T;injection T as <-.
unfold ValWord in E;match type of E with context[negb ?x]=>destruct(negb x)eqn:D end;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold fix_clock in E;cbn beta iota in E.
- injection E as <- <-;intro G;change(Yj s tx 0=panSem.Word(n2w 0))in G;rewrite Cell in G;injection G as ->;vm_compute in D;discriminate D.
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as <- <-;intros;reflexivity.
Qed.

Theorem YkrC {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start Yop s ->
Ya s(strlit "nal")(n2w 0) \/ exists tx n,Ya s(strlit "tx")tx /\Ya s(strlit "nal")n /\Yj s tx 216=panSem.Word n /\ Yj s tx 0<>panSem.Word(n2w 0).
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(YN _ _ C _ _ Seen)as Ce.
pose proof(YhsT _ _ _ _ D)as ->.
destruct(YoS _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi)Call)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Eval & ->).
assert(Ne:YbS6<>Yop)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcAM YbS6 Yop _ _ Ne Edge)as Run.
unfold YbS6 in Run;destruct(YpI _ _ _ _ Run)as[(w & Test & Non & SetRun)| ->].
- destruct(YcU _ _ _ _ SetRun)as(v & Read & ->);destruct(Yhm _ _ _ Read)as(n & ->).
destruct(YJV _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaS|split;[exact Cell|]]].
intro G;change(Yj z tx 0=panSem.Word(n2w 0))in G.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;repeat rewrite FLOOKUP_UPDATE in Tx;change(FLOOKUP(locals en)(strlit "tx")=Some(ValWord tx))in Tx.
change(OPT_MMAP(eval(set_var(strlit "nal")(ValWord(n2w 0))en))[Var Local(strlit "tx")]=Some vs)in Args.
assert(Arg:eval(set_var(strlit "nal")(ValWord(n2w 0))en)(Var Local(strlit "tx"))=Some(ValWord tx))by exact Tx.
cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "tx_has_access_list")=Some([(strlit "tx",One)],(Yh guestFn_tx_has_access_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(V:val=ValWord(n2w 0)).
{ eapply YiNX;[|exact Eval|exact G]. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
subst val.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as Eq;apply Non;exact(eq_sym Eq).
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdXx.

Module QdXy.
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
Import QaB Qax3 Qaxy Qaw9 Qaws Qdm QVe Qb2 Qafj Qb0 QT Qah QU QahM Qb7 Qdh Qau QKS QJO QpB Qtp Qan QJe Qaj QaN QvY Qej Qba Qb4 Qaxa QQ Q2j QLf QpZ Qab Qai Qaf QJ Qo4 Qac Qqh QZ3 Qaa QN QG Qaz Qby Qagm QadW QSO Qam Qlz.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y QGI Qan6 Qcx Qms Qaok QY QiK QNW Qa8.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qzg QUw Qap8 Qarh QeW.
Import QZE Qcx.
Import QCA.
Import Q7x QaQF QaQE QasC QaeD QWj QaaC.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdgW QaZp.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QaN QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b QSN Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 Qcx QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt QOe Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qco3 QdXv QdXw QdXx QaPY QaTR.
Definition Ydxg {F}(u:state 64 F) := exists m,
Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64 /\
(0<m ->exists tx,Ya u(strlit "tx")tx /\priced_rows u tx /\Yj u tx 0<>panSem.Word(n2w 0) /\Yj u tx 216=panSem.Word(n2w m)).
Theorem YiTY input ctxt s0 k cut u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
Ynu start(cut+1) ->Ygd start(cut+1) ->YhD start(cut+1) ->
reached QG.entry_call start Yop u ->cut+1<=clock u ->Yo u array ->Ydxg u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
destruct(Yea3 start u M Ru)as(en & mid & e & Ren & Fresh & Way & Tail).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(Ya0U input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))
as(b & bo & arr & pl & rows & n & bs & ws & Rb & Pl & _ & _ & Places & Sponge & Cat & St).
pose proof Places as(b2 & _ & _ & _ & _ & Sw & Low & _ & _ & _).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en M Ren)as(init0 & _ & _ & _ & _ & _ & Seen & ToEn & _).
destruct(YNz start init0 M Seen)as(b3 & At & ToLoop).
pose proof(YfZ start b b3(proj1 M)Rb At)as <-.
pose proof(YaH _ _ _ _ ToEn).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist & Gap & Span).
pose proof St as(((Cat2 & _) & _) & _).
destruct(Yew0 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)
ltac:(pose proof(proj2 Cat2)as((idx & hx & k0 & lg & ow & tb & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _);exact N)Hist Gap)
as(Init & Body & Mb & Seed & Sp & BsBo & BoArr & KeyEnd & (KW & RetAt) & Bs88 & BeforeKey & KeyBound & Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start Yd1 iter ->YCN iter)
by(intros iter T R;exact(proj1(Span iter T R))).
destruct(Yj29 input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init
(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)
as(_ & _ & _ & _ & tx & ts & Name & Ne & H & _ & Keep & (Keys & Band) & Floor & Price).
assert(Re:reached QG.entry_call start Yeo e).
{ eapply Yn;[exact Ren|rewrite Ya02;eapply Yn;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YcHo start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)
as(Nu & Ku & m & Nal & Size & Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records & Field & Data);exists tx;split;[exact Nu|split].
- destruct(YdNy start en(cut+1)tx M Ren ltac:(lia)Input Name)as(_ & Pre & _).
pose proof(YgGn en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q & count & widths & _ & _ & _ & _ & _ & (old & f & stack & Ptr & OrdE & Fit & _) & _).
exact(YgGn e u tx old(proj1 Keys)(proj1 Ptr)
(fun a _ End=>YcPx start e u a old M Re Tail(proj1 Ptr)End(proj1(proj2 OrdE)))Pe).
- split;[|exact Field].
destruct(YkrC start u(proj1 M)Ru)as[Zero|(t & w & Tx & _ & _ & Tag)].
+ unfold Ya in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+ unfold Ya in Tx,Nu;rewrite Nu in Tx;injection Tx as <-;exact Tag.
Qed.
End QdXy.

Module QbRh.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
 
Import Q56 QcA1.
Import QcA2 QcA3.
Import QdXu QdXy Qco3.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start Yop u ->0+1+1<=clock u ->Yo u array ->Ydxg u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in *.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U0 & P0).
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts(N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0(N.le_0_l _)U P)as(Txs & _).
pose proof(YAv input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YiTY input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,Ya9p m goal YCy Yop ->spine_slot m(strlit "nal")Y7a=true ->
m Yop=false ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,Ya9p m goal(Yfy "al_keys")YA2 ->spine_slot m(strlit "nkeys")YA2=true ->goal<>YA2 ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ Yekq covered_decoded)))).
intros input ctxt s0 k(D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yad _ _ _ D)as B.
set(start:=set_clock k s0)in *.
assert(Rows:forall u array,reached QG.entry_call start Yop u ->Yo u array ->Ybbk u array).
{ intros u array Ru Hp;apply(YeKb 2 start u array);refine(Rows0(YhN 2 u)array(You 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YcA6 start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(YbAh start u Yop M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:Ydxg u)by exact(Decoded(YhN 2 u)array(You 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n & Nal & Small & Data).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yop in P0.
inversion P0;subst;[exfalso;unfold Yop in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ Y7a _|-_=>
assert(Edge:child_run Yop u Y7a(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))
by(unfold Yop;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybba u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold Ya;rewrite(YBr _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & _ & (p & c & ws & _ & Q & _ & _ & Fund) & Tag & Field).
rewrite Field in Q;injection Q as <-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(YcA6 start x m goal _ _ Route M R)as(t & At & Path).
destruct(Ye9 _ _ _ _ _ _ address_array_route(proj1 M)At)as(u & Ru & Way).
destruct(YbAh start u Yop M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Ydtv u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
assert(Ct:Ydxg u)by exact(Decoded(YhN 2 u)array(You 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' & Nal' & Fit' & Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0 & Tx' & Price & Tag & _).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as <-.
exact(YiT1 u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path Slot);exact Kc.
+ exact Lc.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH warm_mark warm_loop)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Yfh5(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH copy_mark copy_loop)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YejH(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YahQ s ->q<>YahQ ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH Y6E YahQ)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ye86(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(YacH warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YfhT as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(YacH copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Yejy as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(YacH Y6E YahQ)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ye83 as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Ycj QG.entry_call start warm_body row ->
Ycj QG.entry_call start warm_loop(scan_cost(below(strlit "i")YadB)warm_body row(address_limit+1)).
Proof.
apply YaNe;[discriminate|exact(YcXf)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YadB in *;cbn[eval OPT_MMAP]in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yagu(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w(n+1));split;[unfold YadB;cbn[eval OPT_MMAP];pose proof(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:Ycj QG.entry_call start Y74 row ->
Ycj QG.entry_call start copy_loop(scan_cost(below(strlit "i")YbuS)Y74 row address_limit).
Proof.
apply YaNe;[discriminate|exact(YeHH)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nal")Y74 st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:Ycj QG.entry_call start YWU row ->
Ycj QG.entry_call start YahQ(scan_cost(below(strlit "i")Ya6z)YWU row slot_room).
Proof.
apply YaNe;[discriminate|exact(YcXe)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nkeys")YWU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
End Loops.
End QbRh.

Module QdgY.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QE5 QaVI QDB QaOT.
Import Qbqn Qam QJ9 QaPE QnC.
 
Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl")))
(DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)]
(Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]])))
(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Ygt push_price)].
Lemma YjAz:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlbH F:@spec_ok F(strlit "memcpy") (Ygt 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(QE5.YaaL F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold Yjg,YjN;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_lst_push));[tables;[exact(Y2G F)|exact(YlbH F)]|exact YjAz|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in *;lia|apply Hr;[unfold push_price,after in *;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;
unfold after,Yjg,YjN in *;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Ycm F YI log_loop log_loop_price.
Proof.
refine(Yta F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(YfE(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m /\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m & -> & Ch & Co);pose proof(Yamo _ 8 m eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[cbv beta;unfold after in *;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in *;lia].
exists(m+1);split;[rewrite <-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in *;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w |- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite <-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(Ydmp _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with |- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>l=E /\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End QdgY.

Module QcR7.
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
Import QfB QM6 QLD Qqq QaL Qad Qae QQ QZ QaJ QaF QY QT QN Qbd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YbWH {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,
Yo s hp /\YfF s l data n cap /\0<cap /\n<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n Yy /\forall a,P a ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/ w2n l+24<=w2n a) /\
(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).

Theorem Yklz {F}(s z t:state 64 F)l P n cap key e rv value:
mapped s ->YbWH s l P n cap ->
evaluate(Yh guestFn_lst_push,YR9 s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
YbWH t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp & data & Heap & Words & Pos & Size & Header & (End & Limit) & Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
assert(Protected:YaDO s l P).
{ apply(YaWR s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(YbiO(YR9 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(YbMN s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
injection Value as <-.
intros writer Val Write.
destruct(YbE writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n(if n<?cap then hp else Yaa hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test;
[apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' & Size' & Head' & End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yaa hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yaa hp(n2w(8*cap*2))),base;split.
+ unfold Yo;rewrite(proj2(Ybi _ _ _ _ Write));exact Frontier.
+ split.
* destruct New as(B' & N' & K');unfold YfF,Yj in *.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
* split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & HD & DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End QcR7.

Module QdgZ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaH Qay QdG.
Local Opaque source_work.
Theorem Ylgl {F}(s t:state 64 F)l data n cap esz rv:
Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
forall k,source_work YI(Yh guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite Ybn in W.

destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(YsV s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(YsV one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l /\Ya entry(strlit "n")n /\Ya entry(strlit "cap")cap /\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yh,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as <-;vm_compute;discriminate.
Qed.
End QdgZ.

Module QdXz.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QcR7.
Import QdgZ QaH Qay QdG.
Local Opaque source_work.
Lemma Ylgp {F}(s t:state 64 F)bo l(P:footprint)n cap k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yaj s bo 40 l ->YbWH s l P n cap ->evaluate(YwG,s)=(None,t) ->
source_work YI YwG s=Some k -> n<cap ->k<=1200.
Proof.
intros M Bo(Dom & Ptr)Live Run W Small.
pose proof(YIA _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(Yuk _ _ _ _ Store)as(v & Val).
destruct(Yhm _ _ _ Val)as[w ->].
destruct(YaxN false s pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt s _ _ _(Ydy s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Ybn in W;unfold YwG in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp & data & H & (B & Len & K) & Pos & Size & Head & (End & Lim) & _).
assert(Fit:cap<dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(YaQ YI(Yh guestFn_lst_push)(YR9 s l))as(j & J).
pose proof(Ylgl(YR9 s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K
ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold Ylp,Yto,Qdt.YCC in W;cbn[option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(YaQ YI p st)as[h A];rewrite A in W;rewrite Ybn in A;cbn[work_layer]in A;
lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold Ylp,Yto,Qdt.YCC in A;cbn[option_map]in A;apply same in A;rewrite <-A in W;unfold Ylp,Yto,Qdt.YCC in W;cbn[option_map]in W;apply same in W;rewrite <-W;match goal with |- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End QdXz.

Module QdXA.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QcR7.
Theorem Ykqx {F}(s t:state 64 F)bo l(P:footprint)n cap:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yaj s bo 40 l ->YbWH s l P n cap ->evaluate(YwG,s)=(None,t) ->
YbWH t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom & Ptr)Live Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y1S false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YIA _ _ _ _ _ _ _ Run)]]. }
destruct(Ya3 _ _ _ _ Tail)as(mid & Store & Step).
destruct(Yuk _ _ _ _ Store)as(v & Val).
destruct(Yhm _ _ _ Val)as[w ->].
destruct(YaxN false s pc ls rt(proj1 M)Enter)as(actual & Operand & -> & Eq).
pose proof(YNt s _ _ _(Ydy s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ya7(strlit "bo")(YR8 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(Yklz s z mid l P n cap(YM8 false)(YakO false)rv w M Live Call Val Store)as After.
destruct(YcU _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End QdXA.

Module QdXB.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QE5 QaVI QDB QaOT.
Import Qbqn Qam QJ9 QaPE QnC.
Import QdgY QNt.
Import Qb6.
Definition Yb3x:N:=Eval vm_compute in match YdL YcaR YwG with Some k=>k|None=>0 end.
Print Yb3x.
Lemma YjxH F:@Ycm F YI YwG Yb3x.
Proof. exact(Ye7 _(YbP2 F)YwG Yb3x ltac:(vm_compute;reflexivity)). Qed.
End QdXB.

Module QcR8.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QA4 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QFT QbB Qch Qax QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ QaL.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.

Import QVM QTd QOl QrA QLD QfB QOq Qqq QSo.

Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QcJ QbN.
Import QNt QIY.
Import QcR7.
Import QdgZ QaH Qay QdG.
Local Opaque source_work.
Import QdXz QdXA QdXB Qboq Qib.
Definition YbSf n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition YcHA:N:=250000000000000.
Lemma YlIi {F}(s:state 64 F)l P n c:YbWH s l P n c ->
0<c /\n<=c /\c<400000000 /\N.log2 c<64.
Proof.
intros(h & data & _ & _ & Pos & Size & _ & End & _).
change(w2n Yy)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem YkgD {F}(s t:state 64 F)bo l(P:footprint)r k:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yaj s bo 40 l ->YC1 s l P ->evaluate(YtP,s)=(r,t) ->
r<>Some TimeOut -> source_work YI YtP s=Some k -> k<=YcHA.
Proof.
intros M Bo Cell Slot(hp & data & n & c & V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yaj u bo 40 l /\YbWH u l P i d /\v=YbSf i d).
assert(Init:I s(YbSf n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold YtP in Run,W.
enough(B:k<=4+Yb3x+YbSf n c)by(unfold YcHA,Yb3x,YbSf in *;lia).
refine(Ycbl YI _ YwG I Yb3x _(YbSf n c)s r t Init Run NT k W).
intros x m v out z(i & d & Mx & Bx & S & Live & ->)G NZ Tick E Good j J.
pose proof(YjxH F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YFQ YwG eq_refl _ _ E)|].
destruct(Ykqx(dec_clock x)z bo l P i d Mx Bx S Live E)as(New & Kept).
exists(YbSf(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(YbSf(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YP _ _ _ _ E Mx)|split].
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ E);exact Bx.
- split;[split|split].
+ rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+ unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
+ exact New.
+ reflexivity. }
change(YI(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))YwG))with 4.
destruct(YlIi _ _ _ _ _ Live)as(Pos & Le & Top & Bits).
split;[|split;[exact Next|]].
all:unfold YbSf,Yb3x in *;
destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(Ylgp(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End QcR8.

Module QdXC.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
Import QbRh Q4g Q0m QaSb.
Definition YbgL(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") && bool_decide(n=strlit "nal")|_=>false end.
Definition YdEi:=Seq YWa YA2.
Definition Ygjy:=Dec(strlit "i")One(panLang.Const(n2w 0))YdEi.
Lemma YgjA:
(forallb(YqF YbgL Yl2)(functions guestAst)=true /\YeS(Yi6 YbgL)QG.entry_call=[YdEi;YWa]) /\
Ypz(heads YbgL)Ygjy /\YbgL YWa=true /\YeS YbgL QG.entry_call=[YWa].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjuK:Ya9p(heads YbgL)YdEi YCy Yop /\
spine_slot(heads YbgL) (strlit "nal")Y7a=true /\heads YbgL Yop=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma YjuS q u s:reached QG.entry_call start q u ->child_run q u YWa s ->q<>YWa ->
Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct YgjA as((D & Only) & Par & Hit & _).
pose proof(YcTR YbgL u s q _ D(YN _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc9 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YdEi in Edge;inversion Edge;subst;reflexivity).
destruct YjuK as(A & B & C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(Yks _ _ _ _ _ Par(proj1 M)Ru Hit)as(x & Rx & Step).
unfold Ygjy in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;apply YaS.
Qed.
Theorem YjuX row:Ycj QG.entry_call start YLX row ->
Ycj QG.entry_call start YWa(scan_cost(below(strlit "i")YbuS)YLX row address_limit).
Proof.
change YWa with(While(below(strlit "i")YbuS)YLX).
apply YaNe;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nal")YLX st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YjuS q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End QdXC.

Module QdXD.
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
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QSo Qak QcJ QaY QbN Qh2 QiC Qiz.
Import QPw Qb3 Qay Qdn Qb6.
Definition dst := YaIh(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):
evaluate(Yaeu,s)=(None,t) ->
exists data i,Ya s(strlit "stable_lp")data /\ Ya s(strlit "i")(n2w i).
Proof.
unfold Yaeu;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YaIh(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YaIh in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qib QaU QG.
Definition remaining {F}(s:state 64 F):N:=
match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(YaRT,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya3 _ _ _ _ Run)as(u & Put & Step).
destruct(destination _ _ Put)as(data & i & D & I).
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Yhm _ _ _ V)as[w ->].
destruct(YbE _ _ _ _ _ _(YbgW s _ data i D I)V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply YBS in Domain as(_ & Limit).
destruct(YcU _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(Ybi _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybc _ _ _ _ Iu)in A;injection A as <-.
unfold remaining,dst;rewrite(YbgW s _ data i D I).
erewrite(YbgW _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yav;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite <-word_add_n2w;apply YaS.
Qed.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)YaRT with Some n=>n|None=>0 end.
Lemma YliJ {F}:@Ycm F YI YaRT row_fee.
Proof. apply(Ye7(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ye9R:N:= YI YahV+(YI YahV+row_fee)*33806089705.
Lemma Ylin {F}:@Ycm F YI YahV Ye9R.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YahV in Run,W.
refine(N.le_trans _ _ _(YnI YI _ YaRT
(fun x n=>mapped x /\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx & ->)G NZ Tick E Good.
split;[intros j J;exact(YliJ(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YFQ YaRT eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YP _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Yg90(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:YeS Yg90 QG.entry_call=[YahV].
Proof. vm_compute;reflexivity. Qed.
Print Ye9R.
End QdXD.

Module Qcfb.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import QaSb QbRh QdgY.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")YbuS)Y74 copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in scan_cost(below(strlit "i")YadB)warm_body YcFl(address_limit+1).
Definition slots_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ya6z)YWU YcBR slot_room.
Import QcR8 QNt.
Import Qb3 Qay QJ QdXC Q4g Q0m.
Definition YeFZ:=Eval vm_compute in match YdL(fun _=>None)YLX with Some n=>n|None=>0 end.
Lemma YjuU:YdL(fun _=>None)YLX=Some YeFZ.
Proof. vm_compute;reflexivity. Qed.
Lemma YjuM {F}:@Ycm F YI YLX YeFZ.
Proof. apply(Ye7(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact YjuU]. Qed.
Definition YjuT:=Eval vm_compute in scan_cost(below(strlit "i")YbuS)YLX YeFZ address_limit.
Import QdXD.
Definition tx_loops:=[(Yg90,Ye9R);(YbgL,YjuT);(copy_mark,copy_price);(inner_mark,YcVv);(YbZg,YaVt);(warm_mark,warm_price);(Y6E,slots_price);(log_mark,YcHA);(Yacz,YaUB)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yh7 YoU message_rows row_table row_price YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB.
Theorem tx_loops_ok:row_counts start ->YbFu start YckY ->List.Forall(Ycg QG.entry_call start)YoU ->
Ycj QG.entry_call start YtP YcHA ->YaaG QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(YIu QG.entry_call start YoU G)as E.
destruct Yc7p as(R1 & R2 & R3 & R4 & R5);destruct Yc9J as(S1 & S2 & S3 & S4 & S5 & S6 & S7).
assert(Inner:YaaG QG.entry_call start YcpF).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YagE start _ _ _(proj1 M)S1(Yfu _ _ _ _(YdCw _))). }
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
pose proof(YNd QG.entry_call start YcpF _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YNd QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YNd QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YNd QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YNd QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)stable_origin(Yfu _ _ _ _ Ylin))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M) (proj2(proj2(proj2 YgjA))) (YjuX start M Counts _(Yfu _ _ _ _ YjuM)))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S3(copy_loop_work start M Counts _ B1))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S1(Yfu _ _ _ _(YdCw _)))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S6(YfZj start M _ B4))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S4(warm_loop_work start M Counts _ B2))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S5(slots_loop_work start M Counts _ B3))|].
apply List.Forall_cons;[exact(YagE start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YagE start _ _ _(proj1 M)S7(YfM9 start M YckY _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End Qcfb.

Module QdXE.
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

Import QGl QaH Qay QgF Qaw QcL Qct QalR QZZ Q2j Qa5 QL1 QYt QaZ QbB QalD Qadi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qmb QL8 QWl QKz QSi QbX Qem Qbs Q49 Qc2 QLu QYs QYW QfT QcT Qda Qi5 Qc0 QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap Q0d Qo8 QEM Qre Qi9 QdE Qft QDD QZ0 QtO Qb7 Qt6 QmI Qrg Qc1 QvC QdD QjX QsX QPD Qly Qa9 QaI Qa4 Q1t QkM QeK QjN Qwk QiK QVK Qxi QCA QaB Qtr Q92 Qw8 Qe4 QqT QlL Qaav Qk1 Qvq QbM Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qg6 Qht QuY Qus Qnw QpZ Q9u QT6 QSx QbR Qxb Qlz QET QbH Qaax Qb2 QfG QEd QCm Qwq QzP Qr6 QTP QaaC QM7 Qo4 QUG QQa QRA QaDF Qa8d Q9d QaZT Qa6K Qti Qo2 Qa8c QaOA Qat Qcv QaL QbL QaF QgV Qfw QdF Qc7 Qbd QaJ Qbl QcG QkH Qg0 QbG Qg7 QfO Qcg QeZ QMl Qana QaP QlA QjZ Qjm Qfs Qci Qbu Qbe Qyb Qd1 Qbr Qbw QbU Qam QiH QarF QxU QJa QrA QaNu Qa4B QPQ Ql7 Qaw1 Qqh QAG Qa8m QOl QaS2 QfB Qak QMN QaCf QaWX QaUu Qaq7 Qayk Qei Qs1 QbK ProtectedGlobal QaG4 Qzn Qbv QCV Qa9r QaNi QrJ Q23 QDI Q2m Qlh QiW Qlf QZb Qarn Qa36 QaYd QmF QbW Qcb QdL Q8h QcH QjB Qh0 Q9F QvN Q9t Qcp QY Qah QSM Qan QaK QbZ Qsk Qn5 QTy Qab QlC Qcn QKX QKO Qaq Qad Qvr Qdj Qcs QSZ Q0y QeW Qb4 Qba Qbk Qiw Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qgr Qae Qnu Q9H Qag Qig QDP Qac QYI Qbx Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S QbY QaW Qapw Qkg Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QgK QdY Qeu QlV Q4I Qajl QavD Qad9 Qavo Qawf.
Import QgA.

Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QaM Qao Qch QaU Qax QaC QAc Qa8 QbJ QjH Qdb Qdy Qbt Qdg QcI QCv QbiJ QaG QaN Qcx Qwr QCB Q7y.
Import Qaf Qdv QeM Qag3 Qde QQw.
Import Basic HostMemory.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QD0 QJV QhM QkJ QC8.
Import Qbhc QbiU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).

Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Qbg QYn QajN QaaG Qai5 QTt Qgi Qgl QkJ QhM.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP.
Import QYI.
Import Qbx.
Import Qao Qqa QaL Qbi Qdu Qol QaI QfC Qf1 Qcu QbO.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.

Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ.
Import Qdg QaF Qac QaJ Qax Qzn QU7 QLK QNt QOq QJa QaG4 QVw QTt QU6.
Import Qd9 QbY Qak QXf QAG QaM Qkg QcI QW3 QIY QOl Qqq QfB QaC QaY QbEd Qct QXw QVp.
Import Qbmf Qatg QbUz.

Import Qb0s QbQH QjH QpJ.
Import QbsP QbiU.

Import QbxK QbUy Qauw QbAQ Qcde.

 

Import QcR8 QY6 QaaG QWU QNt QIY.
Import QaH Qay QdG.
Import QW3 Qib.
Local Opaque source_work.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yvj bs tx msg fence first).
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YF<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YAD bo rcs j).
Local Abbreviation Inv0:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YiZ:=(YiZ bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YN7 O item bs arr tx msg YiZ.
Hypothesis Facts:Yayd O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\(outside YiZ a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\outside YiZ a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yaj s bo 40 l ->YC1 s l P ->reached YtP s q u ->YOu q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yaj u bo 40 l /\YC1 u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold YtP in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya5 _ _ _ _ Next)as[(_ & <-)|(q1 & v1 & E1 & N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YOu outside_transaction q1=true).
{ unfold YwG in E1;inversion E1;subst;[eapply Yeh;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaT _ _ Closed _ _ _ _(Ye5 _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ lazymatch goal with Run:evaluate(YwG,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(YbM2(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New & Kept);
refine(IH(clock z)ltac:(lia)z(YP _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnH YwG=true)_ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj in *;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+ exfalso;lazymatch goal with H:evaluate(YwG,_)=(Some panSem.Continue,_) |- _=>exact(YFQ YwG eq_refl _ _ H)end.
Qed.
Lemma YiVS z hp u:Inv0 z ->reached YbZ caller Yti z ->Yo z hp ->
reached Yti z YwG u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yaj u bo 40 raw /\ YC1 u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_ & No).
destruct(Ya5 _ _ _ _ Inside)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
unfold Yti in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaT _ _(proj1 raw_push_closed)_ _ _ _(Ye5 _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }

pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
pose proof Pz as((RM & _) & _);destruct RM as(hq & old & fresh & warm & Hq & Al & Lim & _).
pose proof(Yc7 z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached YbZ caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YaVs YbZ p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,YiZ b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(Yc7 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:YiZ raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YiZ rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YiZ stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YiZ sd(8*sc))by(right;right;right;split;reflexivity).
destruct(Y3L O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YS in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(Yapm O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YSH O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Ype O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YiZ bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname * struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yex caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:YrO O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YWm O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(Qbhc.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(Qbhc.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YIm O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).

Lemma row_at u:reached YbZ caller YwG u ->
exists Q:footprint,Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yaj u bo 40 raw /\ YC1 u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y5q Ysc YOu outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u YwG(proj1 Mc)At eq_refl)as(z & Path & Inside).
pose proof Storage as St.
pose proof(YaAV O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr & _ & Early0 & _).
assert(B:Before z).
{ refine(YcBX YVw before_leaf Ysc YVv YbZ caller Before(proj1 Mc)
(Yap8 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(YbnY O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0)
(YazP O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)
YbZ Yti z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(Yaqa O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }

destruct St as(_ & Fre & _ & Rows & _).
destruct(Yaml O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp & H & _).
exact(YiVS O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End QdXE.

Module Qcfc.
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

Import QGl QaH Qay QgF Qaw QcL Qct QalR QZZ Q2j Qa5 QL1 QYt QaZ QbB QalD Qadi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qmb QL8 QWl QKz QSi QbX Qem Qbs Q49 Qc2 QLu QYs QYW QfT QcT Qda Qi5 Qc0 QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap Q0d Qo8 QEM Qre Qi9 QdE Qft QDD QZ0 QtO Qb7 Qt6 QmI Qrg Qc1 QvC QdD QjX QsX QPD Qly Qa9 QaI Qa4 Q1t QkM QeK QjN Qwk QiK QVK Qxi QCA QaB Qtr Q92 Qw8 Qe4 QqT QlL Qaav Qk1 Qvq QbM Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qg6 Qht QuY Qus Qnw QpZ Q9u QT6 QSx QbR Qxb Qlz QET QbH Qaax Qb2 QfG QEd QCm Qwq QzP Qr6 QTP QaaC QM7 Qo4 QUG QQa QRA QaDF Qa8d Q9d QaZT Qa6K Qti Qo2 Qa8c QaOA Qat Qcv QaL QbL QaF QgV Qfw QdF Qc7 Qbd QaJ Qbl QcG QkH Qg0 QbG Qg7 QfO Qcg QeZ QMl Qana QaP QlA QjZ Qjm Qfs Qci Qbu Qbe Qyb Qd1 Qbr Qbw QbU Qam QiH QarF QxU QJa QrA QaNu Qa4B QPQ Ql7 Qaw1 Qqh QAG Qa8m QOl QaS2 QfB Qak QMN QaCf QaWX QaUu Qaq7 Qayk Qei Qs1 QbK ProtectedGlobal QaG4 Qzn Qbv QCV Qa9r QaNi QrJ Q23 QDI Q2m Qlh QiW Qlf QZb Qarn Qa36 QaYd QmF QbW Qcb QdL Q8h QcH QjB Qh0 Q9F QvN Q9t Qcp QY Qah QSM Qan QaK QbZ Qsk Qn5 QTy Qab QlC Qcn QKX QKO Qaq Qad Qvr Qdj Qcs QSZ Q0y QeW Qb4 Qba Qbk Qiw Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qgr Qae Qnu Q9H Qag Qig QDP Qac QYI Qbx Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S QbY QaW Qapw Qkg Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QgK QdY Qeu QlV Q4I Qajl QavD Qad9 Qavo Qawf.
Import QgA.

Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QaM Qao Qch QaU Qax QaC QAc Qa8 QbJ QjH Qdb Qdy Qbt Qdg QcI QCv QbiJ QaG QaN Qcx Qwr QCB Q7y.
Import Qaf Qdv QeM Qag3 Qde QQw.
Import Basic HostMemory.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QD0 QJV QhM QkJ QC8.
Import Qbhc QbiU.
Import QdcI.
Import QbsP QpJ Q6S Qb0s QbQH QcnI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdXE QcR8 QNt QWU QaSb QjH.
Import QaH Qay QdG.
Import QTt QOq Qbu QAc Qkg.
Import QLK Qax QaL QaI QIY.
Definition YevE:=match enclosing_on_spine Ysc YOu Y8h Yex with Some p=>p|None=>panLang.Skip end.
Definition YeG0:=match YevE with Seq _ q=>q|_=>panLang.Skip end.
Example YeG2:enclosing_on_spine Ysc YOu Y8h Yex=Some YevE /\
spine_clear YH8 Ysc Yex=true /\
YevE=Seq YtP YeG0 /\excludes_site YOu Y8h YeG0=true /\
forallb(YaE YOu Y8h)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YOu(fst(snd(snd item))))(functions guestAst)=true /\
owned after_message YOu QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeS after_message QG.entry_call=[Yex].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start YwG u ->
exists caller,reached QG.entry_call start Yex caller /\reached Yex caller YwG u.
Proof.
intros M At;destruct(YgxY after_message YOu(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YOu YwG=true))as(o & x & O & Ro & Inside).
pose proof(Yc9 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.

Lemma YkVP(caller u:S):mapped caller ->reached Yex caller YwG u ->reached YbZ caller YwG u.
Proof.
intros M A;destruct YeG2 as(L & Clear & B & Off & Cl).
destruct(Y5q Ysc YOu Y8h Cl _ _ L caller u YwG(proj1 M)A eq_refl)as(w & Path & Inside).
pose proof(YgBN YH8 Ysc _ w _ caller Path Clear eq_refl)as P1.
apply(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YH8].
destruct(Ya5 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply Yn;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaT _ _ Cl YeG0 x YwG u(Ye5 _ _ _ _(YN _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem YkqI input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YcX4 start lower ->
forall u,reached QG.entry_call start YwG u ->exists bo raw(Q:footprint),
Q(bo+n2w 40)%w /\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yaj u bo 40 raw /\ YC1 u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller & At & Inside).
destruct(Ycjd start caller M At)as(site & ls & ret & out & Rs & Enter & Run & Eq).
assert(In0:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & o & del &
World & Layout & Storage & Pk & _ & _) & _ & _).
rewrite <-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller
D M Base At U P World Layout Storage Pk _ u(YkVP caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YgK0:Yjj YtP YcHA.
Proof.
refine(YcjK 14 _ _ _).
- refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)Late.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(YkqI input ctxt s0 k 0 D(fun p s r t A E=>Ya5H 14 s0 k p s r t Late A E)
U1 P1(YcX5 input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold YtP in J;rewrite Ybn in J;cbn[work_layer]in J;unfold Yal in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;
try solve[injection J as <-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as <-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as <-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(YkgD s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End Qcfc.

Module Qcfd.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import Qafy Qcr Qa7N.
Import QT9 QU QaXr QbQK QaQ QdH QrW Qbu2 QaXb.
Import QbLT QcPU QcPV.
Import Qb7t QdfL QdfM QdfN QdfO QdfP QcAy QbL1 QcAz.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem YgnG:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Yb9 _ _ _(YaI _ _ Ydh YbP7)).
intros input ctxt s0 k((M & _) & A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Yb9 _ _ _(YaI _ _(YaI _ _ Ydh YeIA)
(YaI _ _ Ygnu(YaI _ _ covered_creation_finish(YaI _ _ Depth
(YaI _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M & _) & Driver) & V & F & D & N & C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ Call
(YaI _ _ Ygj5(YaI _ _(YgnC false)(YaI _ _ YjCV(YgnC true))))))).
intros input ctxt s0 k((M & _) & P & C & N & E & B);exact(route_process_transaction _ M C P N E B).
Qed.
End Qcfd.

Module Qdg0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Import QaAa QaJ QiC Qa5.
Import Qbd QaEp Qol.
Import QbcS.
Import QQ Qbfu Qbd8 QbcT Qaf Qkn QeI Qay QaH.
Import finite_map.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import QaAa QamR.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbhy Qbhz QbhA.
Import Qg1 QmH QaUk.
Import Qbc1 QaNL.
Import Qbhx QbhB QaWC QbcU QaK4 QG.
Import Qb3.
Import QAi QM9 Qhw Qb6 QcdU QbN QdG QaH.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qdf QU QaYc QaEN Qrp QzC QasQ QbEJ Qay3 QbA.
Local Abbreviation YaJq:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match YdL(fun _=>None)YazZ with Some n=>n|None=>0 end.
Lemma prefix_round_checked:YdL(fun _=>None)YazZ=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Ycm F YI YazZ prefix_round.
Proof. apply(Ye7(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(YazZ,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfQ YazZ eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(YazZ,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(YajL(strlit "i")YazZ 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qiu.
Definition Yg6U {F} bound(s:state 64 F) (m:N):=mapped s /\exists i n,Ya s(strlit "i")i /\Ya s(strlit "n")n /\w2n n<=bound /\w2n i<=w2n n /\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->
Qdx.YbV s(While YaJq YazZ) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:Yg6U bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(YnI YI YaJq YazZ(Yg6U bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma & i & x & Ai & An & Bx & Ix & ->)G Nz Pos Run Ok.
pose proof(YaVf a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(YaEj(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as <-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YP _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybl(strlit "n")YazZ eq_refl(dec_clock a)u _ Run I);exact An.
- change(YI(While YaJq YazZ))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.

Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Qdx.YbV(set_var k v s)q n) ->Qdx.YbV s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yqr k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition YcJx:N:=200000000000.
Theorem Ycjz {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->YmO s logs<=4294967296 ->
Qdx.YbV s(Yh guestFn_logs_encoded_bound)YcJx.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc s _ _(n2w 8)L)(QbA.loaded_word _ _)Nread)as NE.
change(n=ValWord(Y8(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as <-.
refine(Yze _ _ _ _ 5 _ _).
+ refine(prefix_scan_work 4294967296 _(Y8(memory s)logs 8)_ _ _ Small(N.le_refl _)).
* exact M.
* unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ intros w _ a b j _ _ J;rewrite Ybn in J;cbn[work_layer]in J;injection J as <-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma YgjK {F} key sh f args tail a b(s:state 64 F)vs:
extra.OPT_MMAP(eval s)args=Some vs ->
(forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->
Qdx.YbV(set_locals ls(dec_clock s))p a /\
forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qdx.YbV(set_locals(locals s|+(key,v))u)tail b) ->
Qdx.YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as <-;lia].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as <-;lia.
Qed.
End Qdg0.

Module QdXF.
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

Import QGl QaH Qay QgF Qaw QcL Qct QalR QZZ Q2j Qa5 QL1 QYt QaZ QbB QalD Qadi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qmb QL8 QWl QKz QSi QbX Qem Qbs Q49 Qc2 QLu QYs QYW QfT QcT Qda Qi5 Qc0 QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap Q0d Qo8 QEM Qre Qi9 QdE Qft QDD QZ0 QtO Qb7 Qt6 QmI Qrg Qc1 QvC QdD QjX QsX QPD Qly Qa9 QaI Qa4 Q1t QkM QeK QjN Qwk QiK QVK Qxi QCA QaB Qtr Q92 Qw8 Qe4 QqT QlL Qaav Qk1 Qvq QbM Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qg6 Qht QuY Qus Qnw QpZ Q9u QT6 QSx QbR Qxb Qlz QET QbH Qaax Qb2 QfG QEd QCm Qwq QzP Qr6 QTP QaaC QM7 Qo4 QUG QQa QRA QaDF Qa8d Q9d QaZT Qa6K Qti Qo2 Qa8c QaOA Qat Qcv QaL QbL QaF QgV Qfw QdF Qc7 Qbd QaJ Qbl QcG QkH Qg0 QbG Qg7 QfO Qcg QeZ QMl Qana QaP QlA QjZ Qjm Qfs Qci Qbu Qbe Qyb Qd1 Qbr Qbw QbU Qam QiH QarF QxU QJa QrA QaNu Qa4B QPQ Ql7 Qaw1 Qqh QAG Qa8m QOl QaS2 QfB Qak QMN QaCf QaWX QaUu Qaq7 Qayk Qei Qs1 QbK ProtectedGlobal QaG4 Qzn Qbv QCV Qa9r QaNi QrJ Q23 QDI Q2m Qlh QiW Qlf QZb Qarn Qa36 QaYd QmF QbW Qcb QdL Q8h QcH QjB Qh0 Q9F QvN Q9t Qcp QY Qah QSM Qan QaK QbZ Qsk Qn5 QTy Qab QlC Qcn QKX QKO Qaq Qad Qvr Qdj Qcs QSZ Q0y QeW Qb4 Qba Qbk Qiw Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qgr Qae Qnu Q9H Qag Qig QDP Qac QYI Qbx Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S QbY QaW Qapw Qkg Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QgK QdY Qeu QlV Q4I Qajl QavD Qad9 Qavo Qawf.
Import QgA.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QaM Qao Qch QaU Qax QaC QAc Qa8 QbJ QjH Qdb Qdy Qbt Qdg QcI QCv QbiJ QaG QaN Qcx Qwr QCB Q7y.
Import Qaf Qdv QeM Qag3 Qde QQw.
Import Basic HostMemory.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QD0 QJV QhM QkJ QC8.
Import Qbhc QbiU.
Import QdgT QcR4 QcnG QaPE QnC QuR QJ9 Qb6 Qml QLl Qam.
Import Qch Qax Qbk QaU Qao Qaa QjH Qa8 QAc Qbu Qbak.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import Qb09 Qdg0 Qay QaEN QazQ Qzn QbiJ.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Yl0(Yh7 receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(YcJx+rest_price).
Lemma receipt_computed:Yl0(Yh7 receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qdx.YbV t(Yh guestFn_logs_bloom)56000000000000000000) ->
Ycj enc en rest rest_price.
Proof.
intro Bloom;refine(YQU enc en _ 2(YIu enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in *.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply Yfu,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YCP en logs safe ->
Ycj enc en rest rest_price -> Qdx.YbV en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(YgjK(strlit "bound")One(strlit "logs_encoded_bound")_ rest YcJx rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YZM en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(Ycjz entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YcrN entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YP _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjj enc receipt_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YdP3 Ydh Yf7)));intros input ctxt s0 k(Facts & Callers).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(YbGa caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End QdXF.

Module Qdg1.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi Qkr.
Import QSo Qak QcJ QaY QbN Qh2 QiC Qiz.
Import QPw Qb3 Qay Qdn Qb6.
Import Qib QaU QG QzC QZn Qb0q.
Definition Ybu4:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))]))
(Seq
(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])]))
(Seq
(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])]))
(Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition YcZg:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma YjvJ {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->
exists data i,Ya s(strlit "recs")data /\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold Ybu4;destruct(eval s(panLang.Load One Ybu4))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s Ybu4=Some(ValWord q)).
{ exact(YjvJ _ _ _ L). }
destruct A as(q & Q);pose proof(Ygkj s _ _ _(proj2 M)Q L)as D.
unfold Ybu4 in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite <-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as <-;exact D.
Qed.
Lemma YfnF {F} (s:state 64 F)data i:
Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->
eval s Ybu4=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold Ybu4;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=
match eval s Ybu4 with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data & i & D & I & Dom).
apply YBS in Dom as(_ & Limit);change heapEnd with 33806089704 in Limit.
pose proof(YajL(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[Yuo]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybl(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(YfnF s _ _ D I),(YfnF t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma YjPw {F}:@Ycm F YI ns_row row_fee.
Proof. apply(Ye7(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YeLY:N:= YI YcZg+(YI YcZg+row_fee)*33806089705.
Lemma YjPu {F}:@Ycm F YI YcZg YeLY.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s Ybu4)as[[[a]| |]|];lia).
unfold YcZg in Run,W.
refine(N.le_trans _ _ _(YnI YI _ ns_row
(fun x n=>mapped x /\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx & ->)G NZ Tick E Good.
split;[intros j J;exact(YjPw(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x Ybu4)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YFQ ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YP _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition YgsZ(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma YjPv:YeS YgsZ QG.entry_call=[YcZg].
Proof. vm_compute;reflexivity. Qed.
Print YeLY.
End Qdg1.

Module Qdg2.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 Qml QtR.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Import QAL Qas3.
Import QS1 QaVI Qbqn.
Definition Yfeu:N:=1000+100*YjN.
Theorem Yly9 F:@Ycm F YI(Yh guestFn_count_tokens_in_data)Yfeu.
Proof.
refine(YaeZ[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold Yfeu,YjN in *;try solve[apply Hx;nums].
1:apply(YfE(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=YpG(w2n p)0(w2n c) /\a<=100+100*w2n c));
[eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c & z & -> & Le & Co);pose proof(YbQx(w2n p)(w2n c)(Ymv p)(N.lt_le_incl _ _(Ymv c)));unfold YjN in *;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ymv n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=YpG(w2n p)0(w2n c+1))by(apply YcJ6;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End Qdg2.

Module Qb7J.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QcoG QcoH QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbQ7 Q0Z QaBO.
Import QG Qaa QbQ8 Qdg1 Qdg2 QaSb QaT8.
Definition YdcL:=(strlit "count_tokens_in_data",Yfeu)::Yb9u.
Definition Ygs0:=[(YgsZ,YeLY)].
Definition YgcJ:=YKK Ygs0(Yh7 YdcL)(Yh guestFn_calculate_intrinsic_cost).
Definition YdBv:N:=Eval vm_compute in match YgcJ with Some v=>v|None=>0 end.
Lemma Yjig:YgcJ=Some YdBv.
Proof. vm_cast_no_check(eq_refl(Some YdBv)). Qed.
Definition YbIE:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",YdBv)::YdcL)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",YdBv)::YdcL)(strlit "validate_transaction")=YbIE.
Proof. vm_cast_no_check(eq_refl YbIE). Qed.
Theorem YeBO {F:Type}(start:state 64 F)q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall(Ycg q x)Yb9u ->List.Forall(Ycg q x)YbIE.
Proof.
intros M R G.
assert(T:List.Forall(Ycg q x)YdcL).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _ <- _.
exact(Yfu _ _ _ _(Yly9 F)). }
rewrite <-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(YNd _ _ _ _(YIu _ _ YdcL T)_ _ _ Yjig).
unfold Ygs0;constructor;[|constructor].
intros p H;refine(YaMC _ _ _ _ R _ _ _).
exact(YagE start _ _ _(proj1 M)YjPv(Yfu _ _ _ _ YjPu)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 YbIE).
End Qb7J.

Module QdXG.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
 
Import Q56 QcA1.
Import QcA2 QcA3.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start Yop u ->0+1+1<=clock u ->Yo u array ->YemM u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in *.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U0 & P0).
destruct(YcH _ _ _ U0 P0)as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts(N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0(N.le_0_l _)U P)as(Txs & _).
pose proof(YAv input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YimI input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):=
(forall m goal x,Ya9p m goal YCy Yop ->spine_slot m(strlit "nal")Y7a=true ->
m Yop=false ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,Ya9p m goal(Yfy "al_keys")YA2 ->spine_slot m(strlit "nkeys")YA2=true ->goal<>YA2 ->
reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ Yekq covered_decoded)))).
intros input ctxt s0 k(D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yad _ _ _ D)as B.
set(start:=set_clock k s0)in *.
assert(Rows:forall u array,reached QG.entry_call start Yop u ->Yo u array ->Ybbk u array).
{ intros u array Ru Hp;apply(YeKb 2 start u array);refine(Rows0(YhN 2 u)array(You 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YcA6 start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(YbAh start u Yop M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:YemM u)by exact(Decoded(YhN 2 u)array(You 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n & Nal & Small & Data).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yop in P0.
inversion P0;subst;[exfalso;unfold Yop in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ Y7a _|-_=>
assert(Edge:child_run Yop u Y7a(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))
by(unfold Yop;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybba u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold Ya;rewrite(YBr _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & Floor & Wide & Field).
exact(YimY u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(YcA6 start x m goal _ _ Route M R)as(t & At & Path).
destruct(Ye9 _ _ _ _ _ _ address_array_route(proj1 M)At)as(u & Ru & Way).
destruct(YbAh start u Yop M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=Y9d).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Ydtv u t array Cu H Fit Nal Way)|unfold Y9d;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
exact(Ye0i u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path Slot);exact Kc.
+ destruct(YbAh start t YA2 M B eq_refl At)as(keys & Pk & Low & High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Y9d in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold Y9d in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite <- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _ =>
refine(YhBm t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)
end.
eapply continuation_run;eauto.
Qed.
 
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH warm_mark warm_loop)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Yfh5(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH copy_mark copy_loop)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YejH(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YahQ s ->q<>YahQ ->
Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(YacH Y6E YahQ)x /\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ye86(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(YacH warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YfhT as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(YacH copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Yejy as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(YacH Y6E YahQ)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ye83 as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Ycj QG.entry_call start warm_body row ->
Ycj QG.entry_call start warm_loop(scan_cost(below(strlit "i")YadB)warm_body row(address_limit+1)).
Proof.
apply YaNe;[discriminate|exact(YcXf)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YadB in *;cbn[eval OPT_MMAP]in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yagu(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w(n+1));split;[unfold YadB;cbn[eval OPT_MMAP];pose proof(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:Ycj QG.entry_call start Y74 row ->
Ycj QG.entry_call start copy_loop(scan_cost(below(strlit "i")YbuS)Y74 row address_limit).
Proof.
apply YaNe;[discriminate|exact(YeHH)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nal")Y74 st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:Ycj QG.entry_call start YWU row ->
Ycj QG.entry_call start YahQ(scan_cost(below(strlit "i")Ya6z)YWU row slot_room).
Proof.
apply YaNe;[discriminate|exact(YcXe)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nkeys")YWU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
End Loops.
End QdXG.

Module QdXH.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
Import QdXG Q4g Q0m QaSb.
Import QbsY Qas3.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq
(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1)))
(panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))
panLang.Skip)
(Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition YbUJ:=While(below(strlit "j")nb_exp)blob_row.
Definition Ybn6(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition Yedj:=Eval vm_compute in List.hd panLang.Skip(YeS(heads Ybn6)QG.entry_call).
Definition Yedf:=Dec(strlit "j")One(panLang.Const(n2w 0))Yedj.
Definition YhKO(p:prog 64):bool:=match p with Dec _ _ _ a=>heads Ybn6 a|_=>false end.
Definition Yfvl:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition Yfvr:=Seq Yfvl Yedf.
Lemma Yfvp:
(forallb(YqF Ybn6 Yl2)(functions guestAst)=true /\YeS(Yi6 Ybn6)QG.entry_call=[Yedj;YbUJ]) /\
Ypz(heads Ybn6)Yedf /\Ybn6 YbUJ=true /\YeS Ybn6 QG.entry_call=[YbUJ] /\Ypz YhKO Yfvr.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(Yfvl,x)=(None,y) ->
exists n,Ya y(strlit "nb")n /\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> & w & G & H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(Ygmr(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma YhKT q u s:reached QG.entry_call start q u ->child_run q u YbUJ s ->q<>YbUJ ->
Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n /\w2n n<=6.
Proof.
intros Ru Edge No.
destruct Yfvp as((D & Only) & Par & Hit & _ & Guard).
pose proof(YcTR Ybn6 u s q _ D(YN _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc9 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold Yedj in Edge;inversion Edge;subst;reflexivity).
destruct(Yks _ _ _ _ _ Par(proj1 M)Ru Hit)as(x & Rx & Step).
destruct(Yks _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y & Ry & Body).
assert(L:exists n,Ya x(strlit "nb")n /\ w2n n<=6).
{ unfold Yfvr in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n & B & Bound).
unfold Yedf in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;split;[apply YaS|].
exists n;split;[apply Yav;[discriminate|exact B]|exact Bound].
Qed.
Theorem YhLc row:Ycj QG.entry_call start blob_row row ->
Ycj QG.entry_call start YbUJ(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change YbUJ with(While(below(strlit "j")nb_exp)blob_row).
apply YaNe;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yagu(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YhKT q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QdXH.

Module Qcfe.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QcoG QcoH QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbQ7 Q0Z QaBO.
Import QG Qaa QbQ8 Qdg1 Qdg2 QaSb QaT8.
Import QdXH Qb7J Qb3 Qay Qdn Qb6 QbsO QvI.
Definition row_fee:=Eval vm_compute in match YdL(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Ycm F YI blob_row row_fee.
Proof. apply(Ye7(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YjK:=[(Ybn6,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition YfBS:=YKK YjK(Yh7 YbIE)(Yh guestFn_check_transaction).
Definition Ydmz:N:=Eval vm_compute in match YfBS with Some v=>v|None=>0 end.
Lemma YhY9:YfBS=Some Ydmz.
Proof. vm_cast_no_check(eq_refl(Some Ydmz)). Qed.
Definition Ydmy:=(strlit "check_transaction",Ydmz)::YbIE.
Theorem check_ok {F:Type}(start:state 64 F)q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall(Ycg q x)YbIE ->List.Forall(Ycg q x)Ydmy.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(YNd _ _ _ _(YIu _ _ YbIE G)_ _ _ YhY9).
unfold YjK;constructor;[|constructor].
intros p H;refine(YaMC _ _ _ _ R _ _ _).
destruct Yfvp as(_ & _ & _ & Only & _).
exact(YagE start _ _ _(proj1 M)Only(YhLc start M _(Yfu _ _ _ _ row_work))p H).
Qed.
Print Ydmz.
End Qcfe.

Module QdXI.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbc QA2 QT Qat QZ Qav Qap QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qac QbN.

Import Qws.
Import QU QaC Qca QAI QaY QLp Q9v.
Import QMZ Q9J Q87.
Import QNY.
Import QN7 QJv QKE.
Import Qaa8 QaaW Q88.
Import Q4n Qaa9 Qaba.


Import QQx Q2G Q3g.
Import Q47 Qdi QiJ.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z QNZ.
Import Q1d.
Import QIB.
Import Q3f.

Import Qacy.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l.
Import List.
Import words alignment.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg.
Import QiJ Qh4 QRM QJ Qaa QcA Qcu QbO Qax QbP Qah QaS.
Import alist.
Import Qts.

Import QIB QxZ.
Import Qazy.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.




Import QIH QIA QKe.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Import Q70 QMZ QnC.
Import Qaej QNY.
Import QadZ QN7 QKF QMo QLq QaaI Qaek Qael Qad0 Q5l QadK QUg Q6k.
Import QNZ Qaug Q1d QQx QauP QaaX Qauy QauQ Q47.
Import Qabw Q4f.

Import Q3f Qauf QQx Q4f.
Import Qabv QNT QCU QBd Qtx QDC QCR.
Import QDq QDB.

Import Qafp.
Import Base.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU.
Import Qdt.
Import Q6Y QoY QAL QE5 QGV.
Import Lia List.

Import Qiz Qsx Qi2 QoY.
Import QDB QpT Qb6 Qb3 Qml QtR.
Import QtJ QfX QeI Qa0 QNP Qjl QSm Qu1.
Import Qyy QUx QE5 QAL QGV QNp Qabn QNT.
Import Q8C QxZ QDW Qade.

Import Qauz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Q74 QaVJ.
Definition Ydey:=Ypt lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].
Definition Yd4O p:=awalk lean_rate(op_rows[])op_loops[]Ydey 200[]p.
Lemma warm_cost:Yd4O warm_body=Some 16209571203249 /\ Yd4O YWU=Some 16209571203248.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma YlK4:List.Forall(Yfp lean_rate root start)Ydey.
Proof.
unfold Ydey;apply YavK;[exact(op_rows_hold root start[] (List.Forall_nil _))|apply op_loops_hold|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque Ydey.
Lemma warming_alive p n s:Yd4O p=Some n -> reached root start p s ->mapped s ->has_heap s ->YhV lean_rate s p n.
Proof.
unfold Yd4O;intros Q R M H;refine(YcfZ lean_rate(op_rows[])op_loops[]Ydey root start(op_rows_hold root start[] (List.Forall_nil _)) (op_loops_hold root start) (List.Forall_nil _)YlK4 200%nat p[]n s Q R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QdXI.

Module QdXJ.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import Qh4 QiJ Qa5.
Local Opaque evaluate Yi.
Theorem Yjvx {F} C g body(inv:state 64 F ->N ->Prop)price last
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work YI body(dec_clock s)=Some j ->
match r with None|Some panSem.Continue=>j+C*room u<=price+C*room s /\ exists m,m<n /\ inv u m|_=>j+owed C r u<=last+C*room s end):
forall n s,inv s n ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While g body)s=Some k ->
k+owed C r t<=last+YI(While g body)+(YI(While g body)+price)*n+C*room s.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E as <- <-;cbn[owed resumes];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;injection E as <- <-;cbn[owed resumes];lia|].
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).

destruct(YaQ YI body(dec_clock s))as[j J].
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt j J)as Pd.
rewrite <-Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection W as <-;injection E as <- <-;cbn[owed resumes]in *;nia].
all:destruct Pd as(X & m & smaller & next);
destruct(YaQ YI(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as <-;nia.
Qed.
End QdXJ.

Module Qdg3.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import QiJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QbsO QdXJ Qh4 Qts QxZ.
Theorem YdEt C last {F} root(start:state 64 F)i e b row L:root<>While(below i e)b ->
framed_stride i b=Some 1 ->L<2^63 ->
(forall(st u:state 64 F)pos r,(r=None \/r=Some Continue) ->eval st e=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u e=Some(ValWord pos)) ->
(forall q u s,reached root start q u ->child_run q u(While(below i e)b)s ->q<>While(below i e)b ->
Ya s i(n2w 0) /\exists pos,eval s e=Some(ValWord pos) /\w2n pos<=L) ->
Ycj root start b last ->
(forall s,reached root start b s ->mapped s ->has_heap s ->YhV C s b row) ->
floor_ok b=true ->floor_ok(While(below i e)b)=true ->
Ych C root start(While(below i e)b) (last+scan_cost(below i e)b row L).
Proof.
intros Nr Stride Small Keep Entry Body.
set(I:=fun st:state 64 F=>exists j pos,Ya st i(n2w j) /\j<=w2n pos /\eval st e=Some(ValWord pos) /\w2n pos<=L).
assert(Next:forall(s:state 64 F)j pos(u:state 64 F)r v,Ya s i(n2w j) ->j<=w2n pos ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
eval s(below i e)=Some(ValWord v) ->v<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->
j<w2n pos /\((r=None \/r=Some Continue) ->Ya u i(n2w(j+1)) /\eval u e=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(Ycgu s i e j pos v Hj Up ltac:(lia)ltac:(lia)G Nz)as Lt;split;[exact Lt|intro Way].
pose proof(YajL _ _ _ Stride(dec_clock s)(n2w j)Hj)as X;rewrite Run in X.
split;[|exact(Keep s u pos r Way Up Run)].
rewrite <-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached root start(While(below i e)b)s ->I s).
{ apply YeHy;[exact Nr| |].
- intros q u s R E No;destruct(Entry q u s R E No)as(Z & pos & V & Le);exists 0,pos;split;[exact Z|split;[lia|split;[exact V|exact Le]]].
- intros s v t r R(j & pos & Hj & Le & Up & Fit)G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run)as(Lt & Go);destruct(Go Way)as(Hj' & Up').
exists(j+1),pos;split;[exact Hj'|split;[lia|split;[exact Up'|exact Fit]]]. }

intros Alive Fl Flo s R M Heap r t k E Nt W.
split;[|intro Res;exact(proj2(Yip _ s t r Flo M Heap E Res))].
set(J:=fun st n=>reached root start(While(below i e)b)st /\ mapped st /\ has_heap st /\
exists j pos,Ya st i(n2w j) /\j<=w2n pos /\ eval st e=Some(ValWord pos) /\ w2n pos<=L /\ n=w2n pos+1-j).
destruct(All s R)as(j&pos&Word&Le&Up&Fit).
unfold scan_cost;rewrite N.add_assoc.
eapply N.le_trans with(m:=last+YI(While(below i e)b)+(YI(While(below i e)b)+row)*(w2n pos+1-j)+C*room s);[|nia].
refine(Yjvx C(below i e)b J row last _(w2n pos+1-j)s _ r t k E Nt W) .
2:{unfold J;split;[exact R|split;[exact M|split;[exact Heap|exists j,pos;split;[exact Word|split;[exact Le|split;[exact Up|split;[exact Fit|reflexivity]]]]]]]. }
intros st n v a u(Rs&Ms&Hs&x&z&V&B&T&Fz&->)G Nz Cl Run Nto h Wh.
assert(Rb:reached root start b(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz ltac:(lia))]).
pose proof(YMS C(dec_clock st)b last Fl Ms Hs(fun a u h=>Body _ a u h Rb Ms)a u h Run Nto Wh)as Flat.
destruct(Next st x z u a v V B T Fz G Nz Run)as(Lt&Go).
assert(Again:(a=None \/ a=Some Continue)->alive a=true->h+C*room u<=row+C*room st /\ exists m,m<w2n z+1-x /\ J u m).
{ intros Way A;destruct(Alive _ Rb Ms Hs a u h Run Nto Wh A)as[H U];split;[exact H|].
destruct(Go Way)as[P Q];exists(w2n z+1-(x+1));split;[lia|unfold J;split].
- eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|lia|exact Run|exact Way]].
- split;[exact(YP _ _ _ _ Run Ms)|split;[exact U|]].
exists(x+1),z;split;[exact P|split;[lia|split;[exact Q|split;[exact Fz|reflexivity]]]]. }
destruct a as[[]|];try exact(proj1 Flat);apply Again;auto.
Qed.
End Qdg3.

Module QcA4.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
 
Import Q56 QcA1.
Import QcA2 QcA3.

Import QbRh QdXI QNZ Qh4 Qdg3.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Theorem warm_live row:Ycj QG.entry_call start warm_body row ->
Ych lean_rate QG.entry_call start warm_loop(row+scan_cost(below(strlit "i")YadB)warm_body 16209571203249(address_limit+1)).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXf)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st(proj1 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;unfold YadB in *;cbn[eval OPT_MMAP]in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yagu(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count start Counts _ Rx)as(n & H & Le).
exists(n2w(n+1));split;[unfold YadB;cbn[eval OPT_MMAP];pose proof(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem slots_live row:Ycj QG.entry_call start YWU row ->
Ych lean_rate QG.entry_call start YahQ(row+scan_cost(below(strlit "i")Ya6z)YWU 16209571203248 slot_room).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXe)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st(proj2 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;exact(Yagu(strlit "nkeys")YWU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count start Counts _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
End Loops.
End QcA4.

Module QbVP.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Section Deep.
 
Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with
|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b))
|If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YI p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus(Some(YI p)) (deep_quote b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YauO prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b))
|_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->Ycj root start p n.
Hypothesis prices_ok:Ykr root start prices.
Hypothesis rate_ok:Yfq C root start rate.
Hypothesis Ycsh:forall p,mark p=true ->Ych C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Ych C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as <-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as <-;reflexivity);exact(Ycsh p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply Ykq in Q as(x & y & [= <-] & Q & ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-.
exact(Yb5J C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+ injection Qa as <-;exact(YaPT C _ _ _ _ _ _ _ _ _(Y0P C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QRM.Yb5E C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
End QbVP.

Module QcR9.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Import QaGn QiJ QeS.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Qaca Q91.
Import QMQ.
Import Q5l QaF QaI Qae QbdZ QaS.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qeu Qbyb Qbhe Qh4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yaj b tx 16 acc /\Yaj b acc 24 c /\w2n c<=2097152 /\
room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(YhN c sys)(YhN c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->YbT b tx ->
YZ b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(Yz6 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(Yaj b tx 16(Yv r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yv r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(YcaY b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,YwO,Yo in *;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YaPs start lower ->
forall sys inc(b:S),reached QG.entry_call start Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & Name & _ & _ & Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(YhN 1 sys)(YhN 1 inc)(YhN 1 b)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ Route) (You 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QcR9.

Module QbVQ.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf QbkD QbdZ Qbhe.
Import Qa2v QbIw QOT QiJ.
Import Qa0F QaOU Qbbw QbkJ QbQ9 Qbov.
Import Q5l QbRg QcR9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Definition counted_price m tail:N:=YI Yro+(YI Yamd+(YI Y2A+(YI YazB+
(1+((YI account_loop+(YI account_loop+account_row_price)*m)+tail))))).
Local Opaque Ydw YbX source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 16 acc ->Yaj s acc 24 m ->
(forall z,reached Yro s YbX z ->mapped z ->has_heap z ->Yga C z YbX tail) ->
Yga C s Yro(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root Yro s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI Yro)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Yamd))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold Yamd in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Yfdr y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yaj z acc 24 m)by exact Cell.
replace(YI Y2A)with(YI(Dec(strlit "cap")One(Yccx(strlit "aw"))YazB))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YYq z _ acc m c Az Cz Vc)as ->.
rewrite Yd7A in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yacf C u _ _ _(count_rounds C Yro s u(strlit "i")(strlit "cap")Ydw account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YFS C _ _ _ _ Yd69(Yfu _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbX)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition Ylfc:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YhNv:N:=Eval vm_compute in scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(Ylfc,YhNv,scan_byte).


Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.


 


End Facts.
End QbVQ.

Module QdXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.
Import QbBx.
Import Qab QeS QnC QaS Qae.

Theorem YlD0 {F} (s z t:state 64 F)r:
mapped s ->reached Yar s Yro z ->evaluate(Yar,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok Yro=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YwO;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yar s p u ->absent p=false ->follows_scan p=true /\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 YdbR)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YDk tail_mark YwL(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yhet _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a & w & Ev & G & K)].

destruct(Yip _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End QdXK.

Module Qcff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.

Import QbBx.
Import QD0.
Import QdXK.
Lemma YfVg {F} rate price byte(s:state 64 F):
mapped s ->has_heap s ->floor_ok Yar=true ->
(forall d,(forall z,reached Yar(YhN 1 s)YbX z ->room s<=room z+d) ->
(forall z,reached Yar(YhN 1 s)Yro z ->room s<=room z+d) ->
Yga rate s Yar(price+byte*d)) ->
Yga(rate+byte)s Yar price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(Yip _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yar(YhN 1 s)YbX z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(Yhk7(YhN 1 s)z(YhN 1 t)r M R(YaXf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yar(YhN 1 s)Yro z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YlD0(YhN 1 s)z(YhN 1 t)r M R(YaXf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
Qed.
End Qcff.

Module Qcfg.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf QbkD QbdZ Qbhe.
Import Qa2v QbIw QOT QiJ.
Import Qa0F QaOU Qbbw QbkJ QbQ9 Qbov.
Import Q5l QbRg QcR9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QbVQ.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.


 


End Facts.
End Qcfg.

Module Qb1a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qces QcAA QcRo Qbbt Qbbw QaOU Qbov.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import Qb7w QceP.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YfeS Ydh Yf7)(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YGf ->floor_ok q=true ->(forall y,reached YbX z q y ->calm y q b) ->settled YbX z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbX z q n b In Qq(YoE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(YI outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YI outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YaLu(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YaLu 0 0).
rewrite N.mul_assoc;unfold YaLu;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
normal_paid C YbX z Yi1 lean_price ->
Yga C z YbX(scan_base+low_scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Yd1H C z(economical_price+row_cost lean_price 1747626)tx out m M H(Yb9Q C economical_price YbX z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qb1a.

Module Qdg4.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf QbkD QbdZ Qbhe.
Import Qa2v QbIw QOT QiJ.
Import Qa0F QaOU Qbbw QbkJ QbQ9 Qbov.
Import Q5l QbRg QcR9.
Import QbVQ QceP Qb1a.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Opaque Ydw YbX source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in Qb1a.low_scan_byte+(YI account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,Qb1a.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+Qb1a.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+account_row_price<=(low_both-Qb1a.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:Qb1a.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YI account_loop+account_row_price)low_both Qb1a.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite <-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite <-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys Yro z ->room sys<=room z+d) ->
(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych lean_builder_rate Yar sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(transaction_taken Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7) (YaI _ _ economical_rate(covered_low_row Ydh Yf7))))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga lean_builder_rate s Yro(low_builder+low_both*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).
change(room b)with(room(Yl b))in Took;rewrite <-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(Yaj(Yl b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(Yaj(Yl b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Yacf lean_builder_rate s Yro _ _(builder_counted lean_builder_rate s(scan_base+Qb1a.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys Yro z ->room sys<=room z+d) ->
(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych rate Yar sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Yb9 _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YPG lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qdg4.

Module QdXL.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.

Import QcdX QM9 Qdx QoY Qyy QNp QaBN Qbvd Qi2.
Import Qboq QbQG Q1c Qkr.
 
Definition Yhir {F}(s:state 64 F)m:=forall v u n,eval s YczY=Some v ->
evaluate(YaFe,set_var(strlit "log")v s)=(None,u) ->eval u YeLZ=Some n ->
exists nt,n=ValWord nt /\w2n nt<=m.
Theorem YiEi {F}(s:state 64 F)hp out st pad front data i n:
YP7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
i<n ->Ya8W s data n ->YrF front out(Yu2 s data i+n2w 16)%w ->
Yhir s(w2n(QbA.Y8(memory s)(Yu2 s data i)16)).
Proof.
intros(M & O & H & S & Hi & Cap & Fit)P I Active(_ & Rows) (High & Free)v u z Read Run Field.
pose proof(Ycg0 s data i v P I Read)as ->.
set(row:=Yu2 s data i)in *;set(a:=(row+n2w 16)%w)in *.
set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:Qavt.bloom_inv s hp out st pad front a u).
{ refine(Qavt.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(QaD4.Y78 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QaTp.bloom_inv s hp out st pad front a u).
{ refine(QaTp.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QaD4.Y78 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(QbA.Y8(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(YbU4 u row 16 z L Field);unfold QbA.Y8;unfold a in Keep;rewrite Keep;reflexivity.
Qed.

Lemma YiJt {F}(s:state 64 F)nt m:mapped s ->Ya s(strlit "nt")nt ->
Ya s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->Qdx.YbV s YdcR(4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(YcBx s(strlit "j")(strlit "nt")Y6P nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YHN nt)in B.
pose proof(Ya5Y nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma YhrB p:forall a b,declaration_work p(a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn[declaration_work];try lia;rewrite IHp;lia. Qed.
Definition YdTR:=declaration_work Qavt.bloom_log_row(1+(1000000+declaration_work YaZB(1+(4+4)))).
Theorem Yldd {F}(s:state 64 F)m:mapped s ->Yhir s m ->m<=1048576 ->
Qdx.YbV s Qavt.bloom_log_row(YdTR+1000004*m).
Proof.
intros M Count Small.
assert(Eq:YdTR+1000004*m=declaration_work Qavt.bloom_log_row(1+(1000000+declaration_work YaZB(1+((4+1000004*m)+4))))).
{ unfold YdTR;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m)by lia;rewrite(YhrB YaZB(1+(4+4)) (1000004*m)).
generalize(declaration_work YaZB(1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m)by lia;rewrite(YhrB Qavt.bloom_log_row(1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work YaZB(1+((4+1000004*m)+4))).
rewrite whole_row;apply YVM;intros v V.
apply Yze;[intros r t j;apply(YdgX F);exact M|].
intros u Run;pose proof(YP _ _ _ _ Run M)as Mu.
unfold k;apply YVM;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt & -> & Le).
apply Yze.
- apply(YiJt _ nt);[exact Mu| | |exact Le|exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YP _ _ _ _ Step Mu).
Qed.
Lemma YkVO:YdTR+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YP7 s hp out st pad front /\ YCP s logs(YrF front out) /\
YmO s logs=n /\ Ya s(strlit "p")(Yn6 s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n /\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Definition YdXH {F}(s:state 64 F)hp out st pad front logs n(total m:N):=
YP7 s hp out st pad front /\ YCP s logs(YrF front out) /\
YmO s logs=n /\ Ya s(strlit "p")(Yn6 s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n /\Ya s(strlit "i")(n2w i) /\
YNa s(Yn6 s logs)n=total /\m=40000*(total-YNa s(Yn6 s logs)i).
Lemma YhPI {F}(s:state 64 F)d i n:i<=n ->YNa s d i<=YNa s d n.
Proof.
intro L;replace n with(i+(n-i))by lia;generalize(n-i)as e;intro e;rewrite <-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,YbbV;lia.
Qed.
Lemma YhPL {F}(s t:state 64 F)d n:memory t=memory s ->YNa t d n=YNa s d n.
Proof.
intro E;rewrite <-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!YbbV,IH;unfold Yayc,Yu2;rewrite E;reflexivity.
Qed.
Lemma Ylde {F}(s:state 64 F)hp out st pad front logs n total m:
YdXH s hp out st pad front logs n total m ->Qdx.YbV s rows(4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _(4+0+m)_(Ycbl YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>YdXH s hp out st pad front logs n total fuel)0 _ m s r t Init E Good k W)_);[|lia].
intros x fuel flag res u(Setup & Layout & Len & P & Nn & i & Le & I & Tot & ->)G NZ Live B Ok h Work.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(YaVf x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YaEj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
pose proof(Yldd(dec_clock x)_(proj1 Setup)
(YiEi(dec_clock x)hp out st pad front(Yn6 x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L))res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(Yu2(dec_clock x)(Yn6 x logs)i)with(Yu2 x(Yn6 x logs)i)in Row.
pose proof(YbbV x(Yn6 x logs)i)as Next;unfold Yayc in Next;cbv zeta in Next.
pose proof(YhPI x(Yn6 x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof YkVO as Base;unfold QbA.Y8 in *.
destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(YdT0(dec_clock x)u hp out st pad front Setup B)as(Su & Keep).
destruct(YZM x u logs _ Layout Keep)as(LayoutU & _).
assert(Cn:YmO u logs=YmO x logs)by(unfold YmO,QbA.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yn6 u logs=Yn6 x logs)by(unfold Yn6,QbA.Y8;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->YNa u(Yn6 x logs)j=YNa x(Yn6 x logs)j).
{ intros j Lj;rewrite <-(N2Nat.id j)in *;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in *;rewrite !YbbV,IH by lia;f_equal.
destruct(Cells(N.of_nat q)ltac:(lia))as(C1 & C2 & C3);cbv zeta in C2,C3.
unfold Yayc,Yu2,QbA.Y8 in *;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-YNa x(Yn6 x logs)(i+1)));split;[lia|split;[|change(YI(While _ _))with 4;lia]].
unfold YdXH;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybl(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybl(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Nxt.
rewrite B in Nxt;rewrite <-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=YEx(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Ycm F YI clear_bloom 1000000.
Proof.
refine(Yta F Yayy 4 _[]_(YcaQ F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold Yayy,clear_bloom,YEx,loc;open_step;gwalk;try solve[settle|few_bytes].
all:Y3I;unfold after in *;lia.
Qed.
Lemma bloom_return F:@Ycm F YI(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Yta F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import QaEN.
Lemma count_by_budget {F}(s:state 64 F)logs:
64*YmO s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YNa.
generalize(Yn6 s logs)as d;intro d.
generalize(YmO s logs)as n;intro n.
rewrite <-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold Yayc;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YCP s logs(YrF front out) ->
receipt_budget s logs<=w2n Yy ->
Qdx.YbV s(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=118120000000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,YrF front out a ->memory u a=memory s a).
{ intros a(_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(YZM s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yy)with 2952790016 in Budget.
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:YdXH head hp out st pad front logs(YmO u logs)(YNa head(Yn6 u logs)(YmO u logs))(40000*(YNa head(Yn6 u logs)(YmO u logs)-YNa head(Yn6 u logs)0))).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(Yze rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(Ylde _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(YhPL u head(Yn6 u logs)(YmO u logs)eq_refl)as Hb;change(YNa u(Yn6 u logs)(YmO u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdXL.

Module QcSa.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qa3 QJ Qat QaU9 QaWF.

Import QbVb QdXL Qbal Qdx.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qdx.YbV(set_locals ls(dec_clock en))p 118120000000000.
Import QaEN.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YCP s logs(YrF front buf) ->
receipt_budget s logs<=w2n Yy ->
lreach(Ycx3 g yes no)s Yad0 en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(Ycra s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(YedQ _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:YbY en st pad front)by(unfold YbY in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs & Args & Look & _).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qdx.YbV ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all: destruct(YZM s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,YrF front buf a ->YrF front hp a).
{ intros a(Hi & Free);split;[exact Hi|unfold Y1o in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcSa.

Module QdXM.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.

Import Qaww QbCA QazQ QaEN QaKp.
Import QbLl QbVb QcSa Qa3.

Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:
mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->
Ya s(strlit "logs")logs ->YCP s logs(YrF front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no)s Yad0 t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qd9.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qd9.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YdZg s u guard p P Status)as(L & G & W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YaqC "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qd9.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qd9.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(YXq(loc "cumulative_gas"),v)=(None,y))by(exact(YcU2 _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YP _ _ _ _ Status M).
destruct(YbmM v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybl(strlit "start")(YXq(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:YbY y st pad front)by(unfold YbY;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybl(strlit "logs")(YXq(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,YrF front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y1o in Free;rewrite Area by lia;apply W;lia. }
destruct(YZM s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YP _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QdXM.

Module QdXN.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.
Import QaWF QaD4 Qbq0.
Import QbCA Qbe QqR.

Import QRH QbLl QazQ QaEN Qaww QaKp.

Import QbVb QcSa QdXM Qa3 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YbY s st pad front ->
Ya s(strlit "logs")logs ->YCP s logs(YrF front hp) ->
lreach(Yh guestFn_encode_receipt)s Yad0 t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(YP _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YZM s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YcrN entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YasU=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YasU;cbn[eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(Ycra b t(strlit "buf")YasU _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:YbY c st pad front)by(unfold YbY in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybc _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybc _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YbhE "succeeded")(YbhE "tx_type")YcEv YcvL)head Yad0 t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,YrF front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(YZM s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QdXN.

Module QdXO.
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
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qdl Qbc Qaf.
Import Qax QcG Qct Qpw Qcu QpR QcA QbO Qd8 QcI ProtectedGlobal QaN Qdg Qlb QfC QarF.
Import QCv QRH QMN Qjr Qah QbY Qan QPQ Qiw QaL.

Import Qzn QaCf Qbkh Qaww QazQ.

Import QbiJ QcPJ QdXN QcSa.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:
mapped s ->YjF(Ykk(w2n out+96))s ->YaxP s out ->
reached YbZ s(Yh guestFn_encode_receipt)en ->
Ybjp en ->
forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->
Qdx.YbV t(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros M Floor(Physical & Layout)At Inputs t Path.
destruct(YbGa s out M Floor en At)as(hp & H & Low & Hi).
pose proof(YaNG s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YedO en t(proj1 Me)Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdXO.

Module Qco4.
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

Import QGl QaH Qay QgF Qaw QcL Qct QalR QZZ Q2j Qa5 QL1 QYt QaZ QbB QalD Qadi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qmb QL8 QWl QKz QSi QbX Qem Qbs Q49 Qc2 QLu QYs QYW QfT QcT Qda Qi5 Qc0 QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap Q0d Qo8 QEM Qre Qi9 QdE Qft QDD QZ0 QtO Qb7 Qt6 QmI Qrg Qc1 QvC QdD QjX QsX QPD Qly Qa9 QaI Qa4 Q1t QkM QeK QjN Qwk QiK QVK Qxi QCA QaB Qtr Q92 Qw8 Qe4 QqT QlL Qaav Qk1 Qvq QbM Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qg6 Qht QuY Qus Qnw QpZ Q9u QT6 QSx QbR Qxb Qlz QET QbH Qaax Qb2 QfG QEd QCm Qwq QzP Qr6 QTP QaaC QM7 Qo4 QUG QQa QRA QaDF Qa8d Q9d QaZT Qa6K Qti Qo2 Qa8c QaOA Qat Qcv QaL QbL QaF QgV Qfw QdF Qc7 Qbd QaJ Qbl QcG QkH Qg0 QbG Qg7 QfO Qcg QeZ QMl Qana QaP QlA QjZ Qjm Qfs Qci Qbu Qbe Qyb Qd1 Qbr Qbw QbU Qam QiH QarF QxU QJa QrA QaNu Qa4B QPQ Ql7 Qaw1 Qqh QAG Qa8m QOl QaS2 QfB Qak QMN QaCf QaWX QaUu Qaq7 Qayk Qei Qs1 QbK ProtectedGlobal QaG4 Qzn Qbv QCV Qa9r QaNi QrJ Q23 QDI Q2m Qlh QiW Qlf QZb Qarn Qa36 QaYd QmF QbW Qcb QdL Q8h QcH QjB Qh0 Q9F QvN Q9t Qcp QY Qah QSM Qan QaK QbZ Qsk Qn5 QTy Qab QlC Qcn QKX QKO Qaq Qad Qvr Qdj Qcs QSZ Q0y QeW Qb4 Qba Qbk Qiw Qmv Q5D QhV QiO Qlj Qez Qav Qabu Qabl QcX Qos QeR QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qgr Qae Qnu Q9H Qag Qig QDP Qac QYI Qbx Qbz Qbi QLK Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Q6S QbY QaW Qapw Qkg Qai5 QfR Qh5 Q0h QaR Qi4 QrX QtB Qf3 Qk2 QauJ QgK QdY Qeu QlV Q4I Qajl QavD Qad9 Qavo Qawf.
Import QgA.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QaM Qao Qch QaU Qax QaC QAc Qa8 QbJ QjH Qdb Qdy Qbt Qdg QcI QCv QbiJ QaG QaN Qcx Qwr QCB Q7y.
Import Qaf Qdv QeM Qag3 Qde QQw.
Import Basic HostMemory.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QD0 QJV QhM QkJ QC8.
Import Qbhc QbiU.
Import QdXO QcR4 QcnG QaPE QnC QuR QJ9 Qb6 Qml QLl Qam.
Import Qch Qax Qbk QaU Qao Qaa QjH Qa8 QAc Qbu Qbak.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Import Qb09 Qdg0 Qay QaEN QazQ Qzn QbiJ.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Yl0(Yh7 receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YI enc+(YcJx+rest_price).
Lemma receipt_computed:Yl0(Yh7 receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qdx.YbV t(Yh guestFn_logs_bloom)118120000000000) ->
Ycj enc en rest rest_price.
Proof.
intro Bloom;refine(YQU enc en _ 2(YIu enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in *.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply Yfu,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YCP en logs safe ->
Ycj enc en rest rest_price -> Qdx.YbV en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(YgjK(strlit "bound")One(strlit "logs_encoded_bound")_ rest YcJx rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YZM en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(Ycjz entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YcrN entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YP _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjj enc receipt_price.
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YdP3 Ydh Yf7)));intros input ctxt s0 k(Facts & Callers).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(YbGa caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.


Print receipt_price.
End Qco4.

Module Qco5.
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
Import QCJ Qae7 Qaip QasA Qr2 Qtj Q45 QaW2 Qas Qcz QZ Qap Qbg QaE QaD QaR Qbh QgS Qad.
Import QgD QakH QaG1 QAv QaFl Qh5 Qaa Qbo.
Import QbT QaCN QaAq Qpa Qiu Qqa QbY Qub Q8g QpP Qaq QIP Qae.
Import QaA Qadd QGw QaLQ Qb9 Q9Y QaAp QDp QCT QU Qac QaDR QaG QmP.
Import QY QT QQ QVN Qab QJ QaW Qag QapN Qacu QN QcC.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaA QaVp Qht QT QP5 QaqP QdI QaD QQ QJ QaEj QaFm QaFn QaFo Qacu QVH QaG QN QG Qaz QAy QcC.
Import QaO.
Import words alignment.
Import QaAq Q9Y QaD Qa0m Qh5 Qie Ql2 Qad.
Import QyD.
Import QapN Qb9.
Import QyB QhC Qnl Qaz.
Import QazN QdI Qab.
Import QaA QbT QY QT QU Qcz Qan QZ Qap QaE QQ QJ QaW Q2p QaOf Qacu QeX Qaa QaG QN Qaq QG Qbo QcC Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qi7 QGw QhC QaYX QJ3 QeD QAs Q9Y Qvz Qnl Qhk QbZ QaKP QP7 Qa0l QdY QcC.
Import Qdl Qbc QeE.
Import QaDA Qge.
Import QaEG QC3 Qie QaJQ QaCg QaS4 QBQ Qu7.
Import QRu.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QdR Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QgW QaEY QbA.
Import QnA QaqP Qab Qld.
Import QaYB.
Import QaO QbW QY QaR QtZ QbI QaI Qa9 Qaf.
Import QaZ3.
Import panSem.
Import Qas QdV QaB QT QU QQ Qn5 QKg Qab QJ Qac QaG QN QaO Qae QaT QaA Qa0.
Import Qnu.
Import Q7W Qld QgW Qcj QazE QtZ QfY Qap QbA.
Import QG Qai QaDS QKO QV8 QKX Qbf QaR QVu Qcp QazG QeE Qcd Qa4 Qan Qcs Qao Qf9 QbG QZ Qar.
Import QaYH Qat9 QaYR QaYS QNr Qg6 QaW Qaa Qaj Qau.
Import panProps.
Import QRr QTw Qach Ql2 Qaia.
Import QaA8.
Import QaFl QapN QaEj QyD QaFo QaFn QaFm QazN QyB QaY7 Qalx Qnl Qhk QaXS QaEG QRu QaCg QaYL QaDA QnA QaDS QaWY QaXP QL2 QgW Qbm QaGw Qdl QaCN Qge Qa6 Qwe Qc2 QJ3 Qi7 QP7.
Import QaA QgD Qadd Qkh QaFi QaHy Qab5 QaTP Qae7 Q2r QaG2 QakH QafQ QafR Q45 Q6g Qb9 Qpa Q8N QTz QdA Qas Qcj QY QT QU Q7L QOw QdI Q7q QAU QTF Qjq Qcz Qv2 QZ Qap Qs9 Qcc QaE Qoj QtP Qj8 QQ Qld Qbq QJ Qac Qag QaFK QaUL Qacw Q6i QaHE QaON QMf QauK QAv Qabi Q4w QaPu QaP5 QeX QjA QaG QmP QN Qaq QG Qbh QgS Qnt Qaz Qad Qbo QcC Qae.
Import Qaa Qab Qi8 Qnb QAd.
Import QaZm QaGK.
Import QaQJ Qa0p Qu7 QBf Qlc QhC Q9Y QaW Qa3 Qan3 QCJ Qacu Qby QasA.

Import QaGK QaVd Qkr Qcr QaP QaJ Q9B Qab QaF Qag QaL Qaq Qap Qgn Qah Qce Qad QP2 Q3t QaiR QxN QDE QKd QKb.
Import QCz Qd9.
Import QDK QdP Qow.
Import Qa23 QBT QaE Qac.
Import Qb9 Qnt QMf.

Import QOn Qjq Qoj QoZ Qak Qav QcE Qep QmL QwA QqM Qjz QaS Qpa Qae QZ.
Import Qjy Qa8Z QfB QcY QbS Qf7 Qxg QdA QeJ Qbj Qa5 QaQ QbE QDO QDA QC2 Qu9 QJq QBg Qky Qfq QoJ QoX QaH7 QaeU Qld QbH Qcc.
Import Qlk QD0 Q5k Qt9 QJv Qa80 Qa82 Qgi Qgl QhM QkJ QmQ QaYg Qwr QAl Qsm Qnb QTe QN QT QJ Qch QU QQ QY Qc6 Qlo Qb3 Q1c Qay QaH Qai Qa3y Qaf Qaa QG3 QbD Qao QdC Qau Qa81 QcB QjQ QmW QzK Qcx Qjb Q82 Qm5 QaU Qax Qam Qa3 Qa1 Qcy.
Import QKE Qbop QbQR QbVp Q88 QbZ.
Import QcQ2 Q4n QcQ3.
Import QbBI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb6i Qcn2 QJv QcQ.
Theorem Yhg6:YyE Yiv(Yh guestFn_state_restore)Q4n.YRm.
Proof.
refine(Qbop.budget_inside_late 2 _ _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Yf7))).
intros input ctxt s0 k(D & Facts & Meter & _) (result & last & Top & _ & Ztime)fin LF.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts,Meter;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as Bs.
destruct(YhG(set_clock k s0)M Bs(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(evaluate(Yiv,fin))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ LF Top E)as End.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YeDX input ctxt s0 k 0 fin D(Yagk _ 0 Meter)U1 P1 LF Late)as(Live & _).
intros x rx t w Path Mx.
exact(Qcn2.live_entry_credit x x Mx(Live x Path)eq_refl rx t w).
Qed.
Eval vm_compute in Q4n.YRm.
End Qco5.

Module QbVR.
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
Import Qay QJ Qh4 QnC QaT8 QRM.
Open Scope N_scope.
Section Prefix.
Variable fuel:nat.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint stop_at(d:nat) (p:prog 64):prog 64:=match d with
|O=>p
|S i=>match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>stop_at i q|_=>p end end.
Fixpoint prefix_quote(d:nat) (p:prog 64):option N:=match d with
|O=>Some charge
|S i=>match p with
|Seq a b=>plus(Some 1) (plus(row_quote plain prices rate fuel a) (prefix_quote i b))
|Dec _ _ _ b=>plus(Some(YI p)) (prefix_quote i b)
|DecCall key sh f args b=>plus(Some(YI p)) (plus(match YauO prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (prefix_quote i b))
|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->Ycj root start p n.
Hypothesis prices_ok:Ykr root start prices.
Hypothesis rate_ok:Yfq C root start rate.
Theorem prefix_ok d:forall p n,prefix_quote d p=Some n ->
Ych C root start(stop_at d p)charge ->Ych C root start p n.
Proof.
induction d as[|i IH];intros p n Q Tail.
{ injection Q as <-;exact Tail. }
destruct p;cbn[prefix_quote]in Q;try discriminate Q.
- apply Ykq in Q as(x & y & [= <-] & Q & ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q Tail)).
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
exact(paid_seq C _ _ _ _ _ _(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel _ _ Qa) (IH _ _ Qb Tail)).
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+ injection Qa as <-;exact(YaPT C _ _ _ _ _ _ _ _ _(Y0P C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb Tail)).
+ unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QRM.Yb5E C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb Tail));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Prefix.
End QbVR.

Module QdXP.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qh4 QRM.
Section Bind.
Context {F:Type} (C:N).
Lemma YkZ2 root(start:state 64 F)key sh f args q a b d:
(forall s body ls rt v z,reached root start(DecCall key sh f args q)s -> mapped s ->QJ.entry_call s f args body ls rt -> evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ycj root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Ych C root start q b ->
Ych C root start(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(Yip _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Ycj root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YP _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as <-;injection E as <- <-;injection D0 as <- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U & _);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as <- <-;injection W as <-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End QdXP.

Module QcSb.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.
Definition warm_site(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")
|_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (YdF false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.



Lemma YlqI {F} mark p target:prefix_target mark[]p=Some target ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+ injection E as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+ exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End QcSb.

Module QcSc.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.
Import QcSb Qiq QfC.
Definition hot(p:prog 64):=match p with
|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") || bool_decide(k=strlit "ak")) && bool_decide(f=strlit "htab_new")
|_=>false end.
Lemma Yf8s: forallb(YaE hot YlE)(functions guestAst)=true /\
forallb(YaE hot Yjl)(functions guestAst)=true /\
excludes_site hot Yjl Yf2=true /\
forallb(YaE hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma Ygrt p(s t:state 64 F)h ret q:
YjK[]p=true ->YhO p=true ->excludes_site YlV Yl9 p=true ->
prefix_target hot[]p=Some q ->hot q=true ->
reached QG.entry_call start p s ->heap_at s h ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached QG.entry_call start q u /\ heap_at u ptr /\ w2n h<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H & Al & Low & High)E.
destruct(YlqI _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u & last & Visit & Run & G).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaG low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(YaT _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:Yao0 p s low 0).
{ apply(YaMc p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YadY p s lower(Ykk low)C(Y1P p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct Yf8s as(A1 & A2 & A3 & A4).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
pose proof(YadY p s 0(Ykk low)C(Y1P p s low C NoInit 0 Saved)
hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaG low(globals u))in Floor.
destruct Floor as(ptr & Ptr & Bound & Top).
assert(Ar:Y7 u).
{ refine(YkX hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp & fp & sp & (Hh & _ & _) & (_ & _ & _ & _ & _ & Ah & _ & _)).
change(Yo u ptr)in Ptr.
assert(hp=ptr)by(unfold Yo in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
End QcSc.

Module Qdg5.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.

Definition binding k n half q:=DecCall k One(strlit "htab_new")(YGh n half)q.
Lemma YfuX {F} root(start s t:state 64 F)k n stride half q ret h:
YaSd n stride half=true ->mapped s ->heap_at s h ->
reached root start(binding k n half q)s ->
evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u /\ heap_at u ptr /\ w2n h+Yas stride half<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in *.
destruct(YAU _ _ _ _ _ _ _ _ _ _ At E)as(vs & b & ls & rt & val & z & last & A & L & R & New & Site & Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs' & b' & ls' & rt' & val' & z' & last' & A' & L' & New' & Tail' & ->).
rewrite A in A';injection A' as <-. rewrite L in L';injection L' as <- <- <-.
rewrite New in New';injection New' as <- <-. rewrite Tail in Tail';injection Tail' as <-.
cbn[YGh extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Ydn7 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Yd1q en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qdg5.

Module Qb7K.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.
Import QcSb Qiq QfC.
Import QcSc Qdg5 QiJ Qh4.
Definition Ybmu {F} root(start:state 64 F):=forall p s,hot p=true ->reached root start p s ->Y7 s.
Lemma Yf8q {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->
YB QG.entry_call start 0 ->
Ybmu QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct Yf8s as(A1 & A2 & A3 & A4).
refine(YkX hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Yg03 {F} root(start:state 64 F)k sh n stride half q:
Ybmu root start ->
hot(DecCall k sh(strlit "htab_new")(YGh n half)q)=true ->
YaSd n stride half=true ->
forall s body ls rt v z,reached root start(DecCall k sh(strlit "htab_new")(YGh n half)q)s ->
mapped s ->QJ.entry_call s(strlit "htab_new")(YGh n half)body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+Yas stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms(vs & A & L & _)New.
destruct(Sites _ _ Target R)as(h & fp & sp & Ptr & O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh & _ & _);destruct O as(Low & Top & _ & _ & _ & Ah & _ & _).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[YGh extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Ydn7 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Yd1q en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
rewrite(YD9 z h1(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(YD9 s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qb7K.

Module QdXQ.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qcn3.

Import QbL2 QczD Qcn4 QRM.
Import QbQS QdXP Qb7K QcSc QaRr QbI.
Definition YU9(args:list(exp 64)) (n h:N):bool:=
match args with
|panLang.Const x::panLang.Const y::nil=> N.eqb(w2n x)n && N.eqb(w2n y) (2*h)
|_=>false end.
Lemma Yg0i args n h:YU9 args n h=true ->args=YGh n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[YU9];rewrite Bool.andb_true_iff,!N.eqb_eq;intros[A B].
unfold YGh;rewrite <-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition Ydew k sh f args(q:prog 64):option N:=
if hot(DecCall k sh f args q)then
if YU9 args 20 32 then Some 4248 else
if YU9 args 52 8 then Some 1720 else None
else None.
Lemma YhJU {F} C root(start:state 64 F)k sh f args q a b d:
Ybmu root start ->Ydew k sh f args q=Some d ->
(forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ycj root start body a) ->
floor_ok(DecCall k sh f args panLang.Skip)=true ->
Ych C root start q b ->
Ych C root start(DecCall k sh f args q) (YI(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply YkZ2;unfold Ydew in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new")by(unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(YU9 _ _ _)eqn:A in G.
- injection G as <-;apply Yg0i in A;subst args.
exact(Yg03 _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(YU9 _ _ _)eqn:D in G;[|discriminate].
injection G as <-;apply Yg0i in D;subst args.
exact(Yg03 _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End QdXQ.

Module QbIH.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qcn3.

Import QbL2 QczD Qcn4 QRM.
Import QbQS QdXQ Qb7K.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(YI p))(surcharge b)
|DecCall key sh f args b=>match Ydew key sh f args b with
|Some d=>plus(Some(YI p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(YI p))(plus(match YauO prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YI p+flat)else None
|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:Ybmu root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->Ych C root start p n.
Hypothesis prices_ok:Ykr root start prices.
Hypothesis rate_ok:Yfq C root start rate.
Hypothesis body_ok:Ych C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ych C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply Ykq in Q as(x & y & [= <-] & Q & ->).
eapply Y8r;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply Y8r;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_compute;reflexivity.
+ intros;discriminate.
- lazymatch type of Q with context[Ydew ?key ?sh ?f ?args ?tail]=>destruct(Ydew key sh f args tail)as[d|]eqn:Size end.
{ apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as <-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y8r;[refine(YhJU C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+ injection Qa as <-;exact(YaPT C _ _ _ _ _ _ _ _ _(Y0P C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QRM.Yb5E C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End QbIH.

Module QcSd.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qh4 QaRr.
Local Opaque evaluate Yi.
Lemma fresh_room {F}(s mid:state 64 F):
mapped s ->Y7 s ->evaluate(Qc1.fresh_tx_call,s)=(None,mid) ->
room mid + row_bytes <= room s.
Proof.
intros M(h & fp & sp & Ptr & O)New.
destruct(YcW s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),Yevq in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yevj en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(YcSN fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }

rewrite(YD9 mid h1(proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(YD9 s h(proj1 Ptr)ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.

Lemma YeSp {F} C root(start:state 64 F)p q a b flat:
Ych C root start p a ->Ych 0 root start p flat ->
Ych C root start q b ->
forall s,reached root start(Seq p q)s ->mapped s ->has_heap s ->
(forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->
Yga C s(Seq p q) (1+N.max a(flat+b-C*row_bytes)).
Proof.

intros P Flat Q s Re M H Grow r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YP _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2 & Y2).
pose proof(proj1(Flat s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H None u j L ltac:(discriminate)J))as Cost.
pose proof(N.mul_le_mono_l _ _ C(Grow u eq_refl))as Space;rewrite N.mul_add_distr_l in Space.
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End QcSd.

Module QdXR.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J.

Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.

Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg QbL3.
Import QdgU Qce8 Qb0M QbcM.
Import QbVz.
Import Qce9 Qcfa.
Import Qbov QbRg.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start Yar sys ->Ych YrH Yar sys(Yh guestFn_run_frames)joint_frames_total) /\
Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _(joint_frames_hold A C)(QbcM.signer_delegation(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R & D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(YPG QbcM.YbT1 YrH y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 Qco4.
Import Qb7J Qcfe.
 
Definition way_price loops c l p:=exit_price(YKK loops c)c(Ydb l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YKK Ydb.
Theorem way_table_ok loops c names:Ykr root start c ->YaaG root start loops ->forall l m,Yfq C root start(Ydb l) ->
way_table loops c l names=Some m ->Yfq C root start(Ydb m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as <-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YLy C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as <- <- <-.
exact(Ycmv _ c(Ydb l)C root start(YNd root start loops c E L)E R p n W).
Qed.
End Table.

Definition sign_tx:list(mlstring*N):=((strlit "state_restore",Qbvw.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y50)::Ydmy).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QbcM.signer_flat)]).
Import QcQ QbVP Qco5.

Definition tail_tx:=(strlit "state_restore",Q4n.YRm)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yh7 tail_tx) []Yiv with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yh7 tail_tx) []Yiv=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Definition depth_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)pre_seed
[strlit "depth0_prepare";strlit "process_message"]with Some l=>l|None=>[]end.
Lemma depth_checked:way_table[] (Yh7 sign_tx)pre_seed[strlit "depth0_prepare";strlit "process_message"]=Some depth_rows.
Proof. vm_cast_no_check(eq_refl(Some depth_rows)). Qed.

Lemma tail_position:QbVR.stop_at 6%nat creation_body=Yiv.
Proof. reflexivity. Qed.
Definition creation_quote:=QbVR.prefix_quote 10%nat tail_fee(YKK[] (Yh7 sign_tx)) (Yh7 sign_tx) (Ydb depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import QcA4 QbVP.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Y6E p then true else Yacz p.
Definition live_fee(p:prog 64):=if warm_mark p then QaSb.YcFl+QvI.scan_cost(QvI.below(strlit "i")YadB)warm_body 16209571203249(address_limit+1)
else if Y6E p then QaSb.YcBR+QvI.scan_cost(QvI.below(strlit "i")Ya6z)YWU 16209571203248 slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(Yakd+0)+exit_fee).
Import QbVQ Qcff Qcfg Qdg4.
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+Y8d.
Import QbIH Qb7K.
Definition small_quote:=QbIH.surcharge YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows).
Import QcSd QaRr QaKY Qaw.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=YdF false.
Definition first_quote:=row_price[] (Yh7 sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YOa first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YOa(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-YrH*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-YrH*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-YrH*22000));lia.
Qed.
Print small_flat.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QbIH.surcharge Yh7 YoU message_rows row_table way_table exit_price row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem both_local:Ybmu QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat ->
row_counts start ->YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
(forall sys,reached QG.entry_call start Yar sys ->Ych YrH Yar sys(Yh guestFn_run_frames)joint_frames_total) ->
Ych YrH QG.entry_call start Y7D del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga YrH x Yar(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YcNt(Frames x Rx) (Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed depth_rows Seed depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb pre_rows)400%nat YrH Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(vm_compute;reflexivity)Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ybmu Yar x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(QbIH.surcharge_ok YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
pose proof(YeSp YrH Yar x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Later x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QbL3.
Definition both_rate:=YrH+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(Qbvl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End QdXR.

Module QcSe.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.
Import QcSb Qiq QfC.
Import QcSc Qdg5.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YlJO {F} (start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start(YdF false)s ->heap_at s h ->
evaluate(YdF false,s)=(Some(panSem.Return ret),t) ->
exists ptr,Yo t ptr /\ w2n h+5968<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(Ygrt start M B U P(YdF false)s t h ret warm_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl At H E)as(a & ta & ha & Ra & Ha & La & Ea & Ga).
destruct(YfuX _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b & tb & hb & Rb & Hb & Lb & Eb & Gb).
destruct(Ygrt start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c & tc & hc & Rc & Hc & Lc & Ec & Gc).
destruct(YfuX _ _ c tc(strlit "ak")52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d & td & hd & Rd & Hd & Ld & Ed & Gd).
destruct(Yhk key_rest d td(w2n hd)ret(YN _ _(proj1 M)_ _ Rd)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr & Ptr & Grow).
exists ptr;split;[unfold Yo;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yas 24 32)with 4248 in Lb;change(Yas 56 8)with 1720 in Ld;lia.
Qed.
End QcSe.

Module QbMt.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRr QcSe.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yar s ->mapped s ->YaL s h fp sp ->YbK h fp sp ->
evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
exists h',Yo t h' /\w2n h+row_bytes<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc1.fresh_tx_call(YdF false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Qc1.fresh_tx_call _ s t ret eq_refl E)as(mid & New & Tail).
destruct(YcW s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),Yevq in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yevj en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(YcSN fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(YlJO start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2 & H2 & G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yd1 st ->evaluate(Yd1,st)=(None,u) ->
sourceBase<=Y1d st /\Y1d st+row_bytes<=Y1d u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ybtj start st 0 M B U P(N.le_0_l _)At)as(h & fp & sp & (Ph & _) & (Low & High & _)).
change(Yo st h)in Ph.
destruct(YaQ YI Yd1 st)as(k & W).
destruct(YbEt st u k(proj1 Ms)Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & _ & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & _ & To & _).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
destruct(Yhk(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1 & H1 & Grow1).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YcNm start entry 0 M B U P(N.le_0_l _)En)as(h2 & fp2 & sp2 & Ptr2 & Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3 & H3 & Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ybsu _ _ Ph),(Ybsu _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(Y1d s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=Y1d s ->Y1d s+row_bytes<=Y1d u<=w2n Yy ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite <-(N.div_add(2952790016-Y1d u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End QbMt.

Module QcSf.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.
Import QbMt.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 b ->Ycj QG.entry_call start YeU(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start Yd1 u ->has_heap u).
{ intros u Ru;destruct(Ybtj start u 0 Ms Base U P(N.le_0_l _)Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yal tx_guard s)eqn:En.
2:{ change YeU with(While tx_guard Yd1)in Work;rewrite Ybn in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as <-;lia. }
assert(Entry:has_heap s /\ room s<=251658241).
{ unfold Yal in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start Yd1(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(Ybtj start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(YD9 s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard Yd1(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X & _);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Yd1))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:YGj C Yd1 b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh Price))).
intros input ctxt s0 k(D & Facts & Row).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End QcSf.

Module QdXS.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.
Import QbMt.
Import Qb2 QaB.
Theorem YhIq {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YaW u ->has_heap u /\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ eapply(YkX(Ylj "process_unchecked_system_transaction")start u YaW 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(YD9 u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 b ->Ych C QG.entry_call start YeU(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard Yd1(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X & Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Yd1))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End QdXS.

Module QcSg.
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
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh Qac.
Import QYX QjW Qaat Qrw Qb4 Qaz.
Import Qfy QbhF QdT.
Import QaXJ QnZ QbqV QaD.
Definition journal_output_regions key log bo arr b n:=YJu key bo arr b n \/ (b=log /\n=YH).
Import Qlz Qan.
Theorem journal_floor input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall st,reached QG.entry_call start YaW st ->YaG 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ygas input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & Visit & Next & Layout & Gap & Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ydsd Yk9 YqL b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YL0 first hdr bo)by(change(YL0(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:YnG first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(YnG(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(YmH input ctxt s0 k first _ first D Root(reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=YE bs)in *.
assert(Initial:Ycw first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(YdAM input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaH _ _ _ _ Reach);lia])U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
pose proof(YfZ start st b(proj1 M)Seen Visit)as ->.
change(YaG 2717909712(globals(Yl b)));rewrite <-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End QcSg.

Module Qcfh.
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
Import Qa7O Qa3C QrZ Qb2 QaB Qb0 Qbk QaU Qax QcG Qd8 QcI Qdg Qct Qab Qaa QG QN QT QJ Qaf QQ QaS Qai QbG Qiw QOd Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcSg Qdm Qagm Qgo QaN.
Definition YbJK(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition Yfsb f:=Yane f &&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YLb YbJK anywhere)(functions guestAst)=true /\
Ye0 YLb YbJK anywhere QG.entry_call=true /\Ye0 YLb YbJK anywhere YeU=false /\
forallb(YaE YbJK Qct.writer_family)(functions guestAst)=true /\
YBT YaW=true /\
forallb(YaE YbJK Yfsb)(functions guestAst)=true /\excludes_site YbJK Yfsb Yk3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YglU input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YeU s ->YaG 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T & I & O & Closed & Check & X & Off).
destruct(Yft _ _ _ T _ _ _ _ C I O At)as(q & b & Mark & R & Path).
pose proof(Yc9 YLb _ _ _ _ C R Mark)as Z;rewrite YcIx in Z;destruct Z as[<-|[]].
pose proof(YN _ _ C _ _ R)as Cb.
refine(Yo8 YbJK YaW b s YeU 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & u & E & Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaT _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(Yk3,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YX8 b _ Yk9 Cb Run)as(ls & rv & fin & Done & Eq & Reach & _)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply Yn;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qcfh.

Module Qdg6.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.

Import Qb2 QaB.
Import Qcfh QaS QaRr.
Import QbMt.
Definition YfZq b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->

YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 b ->Ych C QG.entry_call start YeU(4+YfZq b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard Yd1(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X & Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YI(While tx_guard Yd1))with 4 in X.
destruct(YglU input ctxt s0 k s D Ms U P At)as(hp & Ph & Low & High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(Ybsu s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold YfZq;nia|exact Heap].
Qed.
End Qdg6.

Module Qco6.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
 
Import Qh4.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->
forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k -> k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Ych C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YP _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as <-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End Qco6.

Module Qb1b.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ Qb7H QbkB.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with
| panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else ordinary c p
| _=>ordinary c p end.

Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>Some last_price
| Datatypes.S j,Seq(While _ _)q=>Ylp 1(Yto(Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>Ylp 1(Yto(item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>Ylp(YI p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Ycj QG.entry_call start YyD bloom_call_price.
Hypothesis Calls:Yafd QG.entry_call start c.
Hypothesis Sys:Ych C QG.entry_call start Ysy a.
Hypothesis Req:Ych C QG.entry_call start request_program d.
Hypothesis Tx:Ych C QG.entry_call start YeU b.
Definition enough p v:=forall n,v=Some n ->Ych C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YFS;[exact Fl|exact(YgGA start c M Bloom Calls p n Q)].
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
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Ysy,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qco6.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qco6.finish_paid C QG.entry_call start QbVO.YO8 last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(Ylp 1(Yto x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qco6.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qco6.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq YeU q)(pool c a b d(Datatypes.S j) (Seq YeU q)).
Proof. intro Q;refine(seq_ok YeU q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma YiBt:terminal QbVO.YO8(pool c a b d O QbVO.YO8).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as <-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaW(pool c a b d 15%nat YaW).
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
exact YiBt.
Qed.
End Block.
End Tail.
End Qb1b.

Module QcSh.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ylj "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjd=[(YaW,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjd.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Ycj QG.entry_call start YaW n ->
region_quote(from_beacon n)silent block_known Yjd=Some k -> Ycj QG.entry_call start Yjd k.
Proof.
intros R Q;refine(Yabo(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjd k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfu QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply Y3M;rewrite one_cut;intros q m[E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI YyD+1561000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCB p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ycj root start YyD new_bloom_price ->
Yafd root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Yabo cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QcSh.

Module QdXT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ylj "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjd=[(YaW,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjd.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Ycj QG.entry_call start YaW n ->
region_quote(from_beacon n)silent block_known Yjd=Some k -> Ycj QG.entry_call start Yjd k.
Proof.
intros R Q;refine(Yabo(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjd k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfu QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply Y3M;rewrite one_cut;intros q m[E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Definition new_bloom_price:N:=YI YyD+2150000000000000000000.
Definition cheaper_marks(p:prog 64):option N:=if YCB p then Some new_bloom_price else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ycj root start YyD new_bloom_price ->
Yafd root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Yabo cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdXT.

Module QdXU.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcgr Qut QD7 Qa0 Qav QaY Qdf.
Import Qcgs Qbu3.
Definition YdIo {F}(s:state 64 F):=exists i,Ya s(strlit "i")i /\ forall n,Ya s(strlit "len")n -> w2n i<=w2n n.
Lemma Yf4t {F}(s:state 64 F)i n:Ya s(strlit "i")i ->Ya s(strlit "len")n ->
eval s YcaO=Some(ValWord(if w2n n <? w2n(i+n2w 64)%w then n2w 0 else n2w 1)).
Proof.
intros I N;unfold YcaO;cbn[eval loc];rewrite(Ybc _ _ _ _ I),N.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n;destruct(_ <? _);reflexivity.
Qed.
Lemma Yhy5 {F}(s t:state 64 F):Ya s(strlit "i")(n2w 0) ->
evaluate(YbkY,s)=(None,t) ->exists i,Ya t(strlit "i")i /\ forall n,Ya t(strlit "len")n ->w2n i<=w2n n<w2n i+64.
Proof.
intros Z Run.
assert(V:YdIo s)by(exists(n2w 0);split;[exact Z|intros;apply N.le_0_l]).
assert(Step:forall(x y:state 64 F)w,YdIo x ->eval x YcaO=Some(ValWord w) ->w<>n2w 0 -> evaluate(YTQ,dec_clock x)=(None,y) ->YdIo y).
{ intros x y w(i&I&Le)G NZ Row.
destruct(Ya3 _ _ _ _ Row)as(v & Call & Inc).
pose proof(Yhv _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")i)by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Inc)as(z & Add & ->).
rewrite(Ybc _ _ _ _ Iv)in Add;injection Add as <-.
exists(i+n2w 64)%w;split;[reflexivity|]. intros n N.
unfold Ya in N;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE,L in N.
change(Ya x(strlit "len")n)in N.
rewrite(Yf4t _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[injection G as <-;contradiction|lia].
}
destruct(Qbu3.while_exit YdIo YcaO YTQ eq_refl(fun x H=>H)Step s t V Run)as((i&I&Le)&G).
- exists i;split;[exact I|]. intros n N;split;[auto|].
rewrite(Yf4t _ _ _ I N)in G.
destruct(N.ltb_spec(w2n n)(w2n(i+n2w 64)%w));[|discriminate G].
rewrite <-(n2w_w2n i),word_add_n2w,w2n_n2w in H.
eapply N.lt_le_trans;[exact H|apply N.mod_le;discriminate].
Qed.
End QdXU.

Module QdXV.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QJ9 Qbvy QQE Qnj Qqg Qbd1.

Import Qu6 Qtx.
Definition YePb:state2:=List.fold_left(take[]) [Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)]] (sharp_table |+ (strlit "sha256_finish",417),[]).
Definition YdBe:=match Yc9r with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YdOL:renv:=[(strlit "rem",(0,63))].
Definition Ygzh:=Qbd1.all_price trial_text YePb 100 YdBe YdOL.
Lemma YdKK F:good F YePb.
Proof.
unfold YePb;apply(plan_good F[] (List.Forall_nil _));split;[|constructor].
apply YNr;[exact(YcBm F)|].
intros ps p sh D;exact(Qbvy.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition YcuQ:N:=31726.
Theorem Yj12 {F}(s:state 64 F):mapped s ->knows s YdOL ->forall r t k,evaluate(YdBe,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YdBe s=Some k ->k<=YcuQ.
Proof.
intros M K r t k E Nt W.
assert(Q:match Ygzh with Some o=>rc o=?YcuQ|None=>false end=true)by(vm_compute;reflexivity).
unfold Ygzh,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite <-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F _ _(proj1(YdKK F)) (proj2(YdKK F)))
(Qbd1.all_loops_ok F trial_text 100 _ _(trial_text_ok F) (proj1(YdKK F)) (proj2(YdKK F)))M K H r t k E Nt W)).
Qed.
End QdXV.

Module QdXW.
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
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QPo QdQ Qcpi Qo9.
Import Qdx QAi Qrp QdG QGy.
Import Qu6 QdXU QdXV Qi2 Qnj Qcy6 Qbvy Qcgs.
Local Opaque evaluate Yi source_work.
Definition YePa:exp 64:=Op asm.Sub[Var Local(strlit "len");Var Local(strlit "i")].
Lemma Ylfg {F}(s t:state 64 F)v:Ya s(strlit "i")(n2w 0) ->
evaluate(YbkY,s)=(None,t) -> eval t YePa=Some v ->
knows(set_var(strlit "rem")v t)YdOL.
Proof.
intros Z Run E.
destruct(Yhy5 _ _ Z Run)as(i&I&Q).
unfold YePa in E;cbn[eval extra.OPT_MMAP]in E;rewrite I in E.
destruct(FLOOKUP(locals t)(strlit "len"))as[[[n]| |]|]eqn:N;try discriminate E.
specialize(Q n N);injection E as <-.
intros x a u A U;cbn[YdOL rassoc]in A.
destruct(YfA x(strlit "rem"))as[->|];[|discriminate A].
injection A as <-;cbn[set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U.
change(Some(ValWord(n-i)%w)=Some u)in U;injection U as <-.
change(0<=w2n(n-i)%w<=63);rewrite YlIR by lia;lia.
Qed.
Definition YfXs:=Yg6f 52 sha_loop_work(4+YcuQ).
Theorem YiI4 F:@Ycm F YI Y2j YfXs.
Proof.
intros s r t k M E G W.

revert r t k E G W.
change(Qdx.YbV s(Seq YdWZ(Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq YbkY Yc9r))) (Yg6f 52 sha_loop_work(4+YcuQ))).
refine(Ys3 s _ _ 52 _(fun r t k=>Ye7 _ YcSs YdWZ 52(f_equal fst checked_sha_sides)s r t k M)_).
intros u Run;pose proof(YP _ _ _ _ Run M)as Mu.
intros r t k E ok W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W).
intros v[= <-]vt vr vk;revert vr vt vk;set(entry:=set_var(strlit "i") (ValWord(n2w 0))u).
refine(Ys3 entry YbkY Yc9r sha_loop_work(4+YcuQ) (fun r t k=>sha_loop_fine F entry r t k Mu)_).
intros z Loop;pose proof(YP _ _ _ _ Loop Mu)as Mz.
change(Qdx.YbV z(Dec(strlit "rem")One YePa YdBe) (4+YcuQ)).
intros r' t' k' E' G' W';refine(Yqr _ _ _ _ _ _ _ _ _ _ E' G' W').
intros x X tx rx j;exact(Yj12(set_var(strlit "rem")x z)Mz(Ylfg entry z x eq_refl Loop X)rx tx j).
Qed.
End QdXW.

Module Qdg7.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdgv QJ9 QmR QaNb QaY QD7.
 
Import Qbvy QdXW.
Definition sha_price:N:=Eval vm_compute in YfXs.
Definition requests_table:specs:=[(strlit "heap_mark",Ygt 2);(strlit "heap_release",Ygt 5);(strlit "alloc",Ygt 84);(strlit "sha256",Ygt sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ Yc5f);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(YyI F _ _ _ _ _ sha_decl(YiI4 F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in *;pose proof(Y70 _ _ In)as Top;unfold YjN in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YbcZ p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Ycm F YI(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Yta F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in *;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with
| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(YfE(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>
apply(YfE(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i & In & -> & Pay);pose proof(Y70 _ _ In)as Top;unfold YjN in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in *;unfold after in *;nia).
reduce;split;[apply Hx;unfold after,slice_step in *;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in *;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w |- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in *;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in *;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in *;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in *;lia.
Qed.


Eval vm_compute in(Qbvy.requests_hash_price,requests_hash_price).
End Qdg7.

Module QcA5.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Import Qaa QdXT.

Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdg7.requests_hash_price else Qbon.block_known f.
Lemma block_known_sound F:@Ydk F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(Qbon.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as <-;rewrite QaUU.requests_decl in D;injection D as _ <- _;exact(Qdg7.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(0,[f])else option_map Y4v(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))Y9P then Some(cost f)else block_known f.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ycj root start YyD new_bloom_price ->
Yafd root start cost ->forall p n,
region_quote cheaper_marks silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Yabo cheaper_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold cheaper_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QcA5.

Module QdYZ.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Definition silent(_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn[reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon(n:N)(p:prog 64):option N:=
if Ylj "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n)Yjd=[(YaW,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote(from_beacon n)silent block_known Yjd.


Theorem priced_head(start:state 64 HostMemory.HostMemory)n k:
Ycj QG.entry_call start YaW n ->
region_quote(from_beacon n)silent block_known Yjd=Some k -> Ycj QG.entry_call start Yjd k.
Proof.
intros R Q;refine(Yabo(from_beacon n)silent block_known(reached QG.entry_call start)(fun _=>true)_ _ Yjd k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(Yfu QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply Y3M;rewrite one_cut;intros q m[E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Import Qaa.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ycj root start YyD bloom_call_price ->
Yafd root start cost ->forall p n,
region_quote bloom_marks silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Bloom Calls p0 n0 Quote.
refine(Yabo bloom_marks silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YCB q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QdYZ.

Module QdXX.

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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz QbVO Qb7H.
Import Qaa Qh4 QiJ Qb7E QcA0.

Definition Yffz:=strlit "build_mpt_indexed".
Definition YdRA(c:mlstring->N)(n m:N) (x:mlstring):N:=if bool_decide(x=Yffz)then n else if bool_decide(x=strlit "compute_state_root")then m else c x.

Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Bloom:Ycj root start YyD bloom_call_price.
Hypothesis Calls:Yafd root start c.
Hypothesis U:Ycj root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:Ycj root start(Yh guestFn_mpt_root)root_price.
Hypothesis Z:forall s,reached root start YO8 s->mapped s->has_heap s->Ycj YO8 s(Yh guestFn_compute_state_root)(Qb7I.Yb9J s).
Lemma YcWA s:reached root start YO8 s ->forall p n,
Ycj root start p n ->Ycj YO8 s p n.
Proof. intros At p n B u r t k Site;exact(B u r t k(Yn _ _ _ _ _ _ At Site)). Qed.
Definition YaPa(s:state 64 HostMemory.HostMemory):=YdRA c(ridge_work((room s+6)/8)set_price root_price) (Qb7I.Yb9J s).
Lemma local_calls s:reached root start YO8 s ->mapped s ->has_heap s ->
Yafd YO8 s(YaPa s).
Proof.
intros Site Map Heap f ps p sh In Decl;unfold YaPa,YdRA.
destruct(bool_decide(f=Yffz))eqn:H.
- apply bool_decide_spec in H;subst f.
assert(D:FLOOKUP Yi Yffz=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _ <- _.
exact(Ylwq s _ _ Map Heap(YcWA s Site _ _ U) (YcWA s Site _ _ R)).
- destruct(bool_decide(f=strlit "compute_state_root"))eqn:J.
+ apply bool_decide_spec in J;subst f.
assert(D:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)))by(vm_compute;reflexivity).
rewrite D in Decl;injection Decl as _ <- _;exact(Z s Site Map Heap).
+ exact(YcWA s Site _ _(Calls f ps p sh In Decl)).
Qed.
End EndPrice.
End QdXX.

Module Qcfi.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Qa7O.
Definition YdjO:list(exp 64):=[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)]);panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)]);loc "rqh"].
Definition Y41:prog 64:=discard "compute_requests_hash" YdjO.
Definition YaFN(p:prog 64):=match p with panLang.Call(Some(None,None))f(panLang.Load _ _::_)=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Lemma YhLt:YeS YaFN QG.entry_call=[Y41].
Proof. vm_compute;reflexivity. Qed.
Example call_after_tail:forallb(cut_entry tail_mark YaFN anywhere)(functions guestAst)=true /\
Ye0 tail_mark YaFN anywhere QG.entry_call=true /\Ye0 tail_mark YaFN anywhere Y41=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example tail_marks:forallb(YaE allocation_mark tail_member)(functions guestAst)=true /\
forallb(YaE YaFN tail_member)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_after_allocation:forallb(cut_entry allocation_mark YaFN within)(functions guestAst)=true /\
Ye0 allocation_mark YaFN within Ygg=true /\Ye0 allocation_mark YaFN within Y41=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yi0j(start s:S):mapped start ->reached QG.entry_call start Y41 s ->
exists b last e,reached QG.entry_call start YaW b /\reached YaW b Ygg last /\
lreach Ygg last YB8 e /\lreach YB8 e Y41 s.
Proof.
intros M At;pose proof(proj1 M)as C.
destruct call_after_tail as(T1 & I1 & O1).
destruct(Yft _ _ _ T1 _ _ _ _ C I1 O1 At)as(q1 & last & Mark1 & R1 & S1).
pose proof(Yc9 tail_mark _ _ _ _ C R1 Mark1)as Z1;rewrite tail_sites in Z1;destruct Z1 as[<-|[]].
destruct tail_after_beacon as(T2 & I2 & O2).
destruct(Yft _ _ _ T2 _ _ _ _ C I2 O2 R1)as(q2 & b & Mark2 & R2 & S2).
pose proof(Yc9 YLb _ _ _ _ C R2 Mark2)as Z2;rewrite YcIx in Z2;destruct Z2 as[<-|[]].
pose proof(YN _ _ C _ _ R1)as Cl.
destruct call_after_allocation as(T3 & I3 & O3).
destruct(Yft _ _ _ T3 _ _ _ _ Cl I3 O3 S1)as(q3 & e & Mark3 & R3 & S3).
pose proof(Yc9 allocation_mark _ _ _ _ C(Yn _ _ _ _ _ _ R1 R3)Mark3)as Z3;rewrite Yfp3 in Z3;destruct Z3 as[<-|[]].
destruct tail_scope as(Closed & Root & Inner);destruct tail_marks as(Alloc & Bloom).
exists b,last,e;split;[exact R2|split;[exact S2|split]].
- exact(YOv allocation_mark tail_member _ _ _ _ Alloc Closed Root Cl R3 Mark3).
- exact(YOv YaFN tail_member _ _ _ _ Bloom Closed Inner(YN _ _ Cl _ _ R3)S3 ltac:(vm_compute;reflexivity)).
Qed.
End Qcfi.

Module QcA6.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QJ9 Qbvy QQE Qnj Qqg Qbd1.
Definition request_map:=sharp_table |+ (strlit "sha256",sha_price).
Definition eight:renv:=[(strlit "n",(0,8))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=Qbd1.all_price trial_text(request_map,[])100 req_body eight.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Ydk F(YaZ request_map).
Proof.
apply YNr;[exact(YcBm F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qbvy.sha_decl in D;injection D as _ <- _;exact(sha_work F).
Qed.
Theorem Yizs {F}(s:state 64 F):mapped s ->knows s eight ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite <-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(Qbd1.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.


Print req_limit.
End QcA6.

Module QcSi.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Qa5l.
Import QTe.












Import Qaf.
Import Qcy QbG QbH.
Import Qld QJq.
Import Qhn QAd.
Import Qa5 QaE Qcz Qjy Qap QbE Qce QaZ Qsm Qnb.
Import Qbj1.
Import QcY.




Import QZc.
Import QXt QsH.
Import QbbY QbhH Qao QU Qac.
Import QaYD QaIi QbfJ QzX QbhI.
Import Qa78.


Import Qa35.
Import Qbla QbfK.


Import Qbjw Qo5 QDv.
Import QiN Qok QFR Qagc.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.

Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Qbc8 Qa9m QaWG.
Import QaMN.
Import QlP Qbjt QaYC QbhJ.
Import Qxd Qgi Qgl QO1 QhM QkJ QmQ QC8 QaN Qwr Qaa Qa3 QbSc QbR9 QbJi Qa7O.
Import Qaww QaYc QasQ QbY Qbal QbEQ Qb0B Qb0C Qb0D.
Import QaH Qay.

Local Opaque evaluate Yi guestAst source_work.
Import QcA6 Qcfi Qcd8 Qnj.
Definition hash_price:=QcA6.req_limit.
Lemma Yexs:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(QcA6.req_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Y41 /\u=s) \/
exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")YdjO p ls rt /\u=set_locals ls(dec_clock s).
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "compute_requests_hash")then Some hash_price else None.
Definition YbHF:N:=YI Y41+hash_price.
Lemma call_quote:Qb6.normal_quote_using(fun _ _=>None)hash_only Y41=Some YbHF.
Proof. vm_compute;reflexivity. Qed.
Lemma Yi0l(s:S):
(forall p ls rt,QJ.entry_call s(strlit "compute_requests_hash")YdjO p ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))p hash_price) ->mapped s ->Qdx.YbV s Y41 YbHF.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YbcU(at_call s)YaFN _(fun _ _=>None)hash_only _ Y41 YbHF _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls & rt & En & ->)]Step.
+ right;unfold Y41,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof Yexs as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold hash_only in Q;destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Eq;[injection Q as <-|discriminate Q].
destruct V as[(-> & ->)|(ls & rt & En & ->)].
+ exfalso.
apply bool_decide_spec in Eq;subst f;rewrite Yexs in D;discriminate D.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.

Theorem hash_entry(s:S)bo idx:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yj s bo 64=panSem.Word idx ->w2n idx<=8 ->
Qdx.YbV s Y41 YbHF.
Proof.
intros M Bo Cell Small;apply Yi0l;[|exact M].
intros p ls rt(vs & Vals & Look & _).
assert(Ad:eval s(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])=Some(ValWord(bo+n2w 64)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bo;reflexivity. }
cbn[YdjO extra.OPT_MMAP]in Vals.
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 56)])))as[x|]eqn:A;[|discriminate Vals].
destruct(eval s(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 64)])))as[y|]eqn:Ld;[|discriminate Vals].
destruct(eval s(loc "rqh"))as[o|]eqn:O;[|discriminate Vals].
rewrite(loaded_value s _ _ _ y Ad Cell Ld)in Vals;injection Vals as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yexs in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch goal with |- Qdx.YbV ?en _ _=>refine(QcA6.Yizs en M _)end.
intros name a u;cbn[eight rassoc];destruct(Qi2.YfA name(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord idx:panSem.v 64)=Some u)in L;injection L as <-.
change(0<=w2n idx /\ w2n idx<=8);lia.
Qed.
End QcSi.

Module QcA7.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ QaB.

Import Qaa QcSh.

Import QcA5 Qcfi QcSi.
Definition YbX9(p:prog 64):option N:=if YCB p then Some QcSh.new_bloom_price else if YaFN p then Some YbHF else None.
Theorem priced_local(base:state 64 HostMemory.HostMemory)root(start:state 64 HostMemory.HostMemory)cost:
reached QG.entry_call base root start ->
mapped base ->Ycj root start Y41 YbHF ->Ycj root start YyD new_bloom_price ->
Yafd root start cost ->forall p n,
region_quote YbX9 silent(known_env cost)p=Some n -> Ycj root start p n.
Proof.
intros Origin M Hash Bloom Calls p0 n0 Quote.
refine(Yabo YbX9 silent(known_env cost)(reached root start)(fun _=>true)_ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))Y9P)eqn:H.
+ intros[= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(Yfu root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold YbX9 in Q;destruct(YCB q)eqn:Mk.
2:{ destruct(YaFN q)eqn:Hq;[injection Q as <-|discriminate Q].
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YaFN _ _ _ _(proj1 M)Site Hq)as Is;change(List.In q(YeS YaFN QG.entry_call))in Is;rewrite YhLt in Is;destruct Is as[<-|[]].
exact(Hash s r t k At Ms E Ok W). }
injection Q as <-.
pose proof(Yn _ _ _ _ _ _ Origin At)as Site.
pose proof(Yc9 YCB _ _ _ _(proj1 M)Site Mk)as In;change(List.In q(YeS YCB QG.entry_call))in In;rewrite YbCX in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QcA7.

Module QcSj.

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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz QbVO Qb7H.
Import Qaa Qh4 QiJ Qb7E QcA0.

Import QdXX.


Section Symbolic.
Variable YbGJ:N.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Hypothesis Yetm:forall cost,region_quote QcA7.YbX9 silent(QcA5.known_env cost)YO8=Some(open_value cost(YbGJ,final_sites)).
Definition Yfte c:=open_value(YdRA c(ridge_work 0 set_price root_price)Qb7I.root_base) (YbGJ,final_sites).
Definition allowance c:=Yfte c+3*(344+set_price).
Lemma YlqW c n m:open_value(YdRA c n m)(YbGJ,final_sites)=
YbGJ+(c(strlit "build_block_access_list_rlp")+(c(strlit "validate_block_access_list_gas_limit")+(m+(n+(n+(n+0)))))).
Proof. reflexivity. Qed.
Section EndPrice.
Variable start:state 64 HostMemory.HostMemory.
Variable c:mlstring->N.
Let root:=QG.entry_call.
Hypothesis M:mapped start.
Hypothesis Hash:Ycj root start Qcfi.Y41 QcSi.YbHF.
Hypothesis Bloom:Ycj root start YyD QcSh.new_bloom_price.
Hypothesis Calls:Yafd root start c.
Hypothesis U:Ycj root start(Yh guestFn_mpt_set)set_price.
Hypothesis R:Ycj root start(Yh guestFn_mpt_root)root_price.
Hypothesis Z:forall s,reached root start YO8 s->mapped s->has_heap s->Ycj YO8 s(Yh guestFn_compute_state_root)(Qb7I.Yb9J s).
Lemma YiKv C:62000000000000<=C ->
Qco6.finish_paid C root start YO8(allowance c).
Proof.
intros Big s At Map H r t j E Nt W.
pose proof(QcA7.priced_local start YO8 s(YaPa c s)At M(YcWA start s At _ _ Hash) (YcWA start s At _ _ Bloom)
(local_calls start c Calls U R Z s At Map H)_ _(Yetm(YaPa c s))s r t j(reached_root _ _)Map E Nt W)as Cost.
refine(N.le_trans _ _ _ Cost _).
unfold allowance,Yfte,YaPa;rewrite !YlqW.
set(n:=(room s+6)/8).
assert(B:n*8<=room s+6)by(unfold n;rewrite N.mul_comm;apply N.mul_div_le;discriminate).
unfold ridge_work,set_price,Qb7I.Yb9J,Qb7I.Yc67;nia.
Qed.
End EndPrice.
End Symbolic.
End QcSj.

Module QdXY.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Strategy opaque[YrA sys_allowed].
Ltac base_const:=lazymatch type of @Ybcx with context[base_addr _=n2w ?c]=>c end.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
 
Definition phase_start(start s0:S)bo arr pl rows n bs cell raw stable rcs:=
w2n bs+80<=w2n(YE bs) /\w2n bs+80<=w2n bo /\
YCR start bo arr pl rows n bs cell raw stable rcs s0 /\Yacd s0 bo arr.
Lemma phase_apart(start s0 s:S)bo arr pl rows n bs cell raw stable rcs:
phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->YYU start bo arr pl rows n bs cell raw stable rcs s0 s ->Yacd s bo arr.
Proof.
intros(_ & _ & L & A)St b len J.
exact(A b len(proj2(Yd4d _ _ _ _ _ _ _ _ _ _ _ s0 s L St b len)J)).
Qed.
Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
 
Definition band_state(s:S):=Yow start s bo arr pl rows n bs cell /\YYU start bo arr pl rows n bs cell raw stable rcs s0 s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yl t=Yl s ->R s ->R t.
Proof.
intros M E(A & St);destruct Geo as(KeyLo & BoLo & L & _).
destruct(YcE6 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B & St2).
exact(conj B(Yaij _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)).
Qed.
Local Abbreviation level s:=(forall hp,Yo s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:
mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat & St);destruct Geo as(KeyLo & BoLo & L & _).
pose proof Cat as(((_ & (idx & Journal) & _) & _) & _).
destruct Journal as(h & key & log & hdr & tab & H & _ & _ & _ & _ & _ & _ & _ & (_ & _ & (q & Q & Fit & Hi) & _) & _).
unfold Yo in H;rewrite H in Q;injection Q as <-.
destruct(YdK s t(n2w 8)rv(proj1 M)Arg Run)as(p & Ptr & Grow & Limit & Out & Mem & G).
rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
enough(X:Yow start t bo arr pl rows n bs cell /\YYU start bo arr pl rows n bs cell raw stable rcs s t)
by exact(conj(proj1 X)(Yaij _ _ _ _ _ _ _ _ _ _ _ s0 s t L St(proj2 X))).
refine(YbSh start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h(Yaa h(n2w 8))M H _ _ _ D B _ _ Cat(proj1 St)).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- specialize(Grow Hi);lia.
- intros _;exact(Al h H).
- intros a _ _ _;exact(f_equal(fun m=>m a)Mem).
- intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
Qed.
Lemma checked_ready_forward_band ready wrapper:
mapped ready ->level ready ->follows_route Yafr YQe ready YXD wrapper ->
R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p & mid & [= <-] & Step & q & after & [= <-] & Entry & _ & ->).
change(child_run(Seq Yamp Yaqt)ready Yaqt mid)in Step;inversion Step;subst.
match goal with H:evaluate(Yamp,_)=(None,_) |- _=>apply YbGy in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YQg)ready YQg wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as <-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;
assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));
pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;
eapply(band_state_frame fin _(YP _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.

Definition ext_keeps_band s lower:=forall e fin rv,YQf s e ->reached checked s ext e ->
evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin /\level fin.
Theorem checked_prefix_band s sys lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->ext_keeps_band s lower ->
reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YbVR s sys Ms Visit)as(wrapper & Way & Last).
pose proof(Yb8X wrapper sys(YN _ _(proj1 Ms)_ _(Yd3 _ _ _ _ _ Way))Last)as Exit.
pose proof(YaH _ _ _ _ Last)as Cw.
rewrite <-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Yafr)
(Seq Qn4.fresh_tx_call YboZ)s YXD wrapper)in Way.
destruct Way as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YQe)
mid YQe z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(Yd3 _ _ _ _ _ Rest)as W.
pose proof(YaH _ _ _ _ W);pose proof(YaH _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Ent;destruct E as(vs & Args & Look & Tick)end.
all:pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;
assert(Direct:YQf s en)by(unfold YQf;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);
destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done & Level);
pose proof(YP _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;
lazymatch type of Rest with follows_route _ _ ?ready _ _=>
assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));
assert(Mr:mapped ready)by(exact Mf);
pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;
exact(band_state_frame wrapper sys
(path_mapped _ _ _ _ Mr(Yd3 _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in
phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower ->
(forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YvZ en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->
YvZ fin bo arr cap /\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->
YvZ entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->
YvZ t bo arr cap /\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx & Small & Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YQ guestAst _ d0 D)]).
destruct(Yb9j entry t v Run)as(w & last & Way & Body & Frame & Clock).
pose proof(Yd3 _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root WayR))as Mw.
destruct(Ycde w last v Mw Body)as(en & fin & rv & Local & Eval & EntryFrame & FinFrame & SameClock).
pose proof(Yn _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yad _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YbVT input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite <-forward_site_shape in Way.
pose proof(YbVQ input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:YvZ en bo arr cap).
{ exists idx;split;[exact Small|].
exact(YaDE w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame)
(f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf & Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t
(YP _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.

Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaJ8.YbTU=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma append_leaves_aligned(s t:S)ret:
mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaJ8.Ybbn]QaJ8.YbTU,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qat.Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Payload & ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaJ8.Ybbn)as[size|]eqn:Sz;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaJ8.Ybbn;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;
repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;
injection Sz as <-;eexists;reflexivity. }
destruct Word as(w & ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z w val(proj1 M)eq_refl Call)as(p & _ & _ & _ & _ & _ & Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in *.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
pose proof(Yao(strlit "heap_ptr")only_memcpy memcpy_heap(QaJ8.YbTU,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yo in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as <-;exact(Qiu.Ymq _ _).
Qed.
 
Lemma guarded_append_aligned(s t:S)bo arr cap g args:
mapped s ->cap<8 ->YvZ s bo arr cap ->(forall hp,Yo s hp ->aligned 3 hp) ->
evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->
forall hp,Yo t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as <-;exact(Al hp Hp)].
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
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
Local Abbreviation counted s cap:=(YvZ s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yl t=Yl s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yl t=Yl s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.

 
Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:
let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->counted s cap ->(forall hp,Yo s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A & St)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as <-;exact(conj A St)].
unfold call in Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YEB en bo arr idx ->w2n idx<8)
by(intros idx J;pose proof(YbEF en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A St))as(Aen & Sen).
pose proof(Yfqy start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body
(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(YeaQ start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YP _ _ _ _ Body Ms)eq_refl(conj Az _)).
exact(Yaij _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.

Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->counted t 8 /\ K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaB(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u & First & Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YbZ5 s u bo arr cap g args Ms Small C First)
(guarded_append_band s u cap g args Ms Small C _ V First)).
exact(YaJ9 start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->
evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap /\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & rv & mid & last & Args & Look & AtC & Body & AtQ & Rest & Fr & Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm & Vm).
pose proof(YP _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(conj(count_frame last t 8 Fr(proj1 Vl)) (k_frame last t(YP _ _ _ _ Rest Mm)Fr(proj2 Vl))).
Qed.
Lemma tail_return cap e:cap<=8 ->tail_ok cap(panLang.Return e).
Proof.
intros Lim s t v At Run Cut C V;split;[|exact(k_frame s t(path_mapped _ _ _ _ M At)(Yjk _ _ _ _ Run)V)].
apply(count_frame s t 8(Yjk _ _ _ _ Run));destruct C as(i & Hi & St);exists i;split;[lia|exact St].
Qed.
Lemma tail_requests:tail_ok 0 YBx.
Proof.
let p:=eval vm_compute in YBx in change YBx with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return;lia].
Qed.

Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start YiO s ->
evaluate(YiO,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->counted t 8 /\ K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1 & z1 & _ & A1 & E1 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2 & z2 & _ & A2 & E2 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3 & z3 & _ & A3 & E3 & ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in * end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(YeE _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs & pc & ls & rt & value & fin & last & Args & Look & _ & Body & AtQ & Rest & Fr & Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _;reflexivity|discriminate Look]. }
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdK e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp & H & Grow & Hi & -> & Mem & G)end.
pose proof V1 as((((_ & (idx & Journal) & _) & _) & _) & St1).
pose proof Journal as(old & key & lg & owner & tab & Ptr & _ & _ & _ & _ & _ & _ & BoArr & Out & _).
destruct Out as(_ & _ & (base & Pb & End & Lim) & _).
change(Yo s1 hp)in H;unfold Yo in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as <-;injection Pb as <-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1 & w1 & [= <-] & B1 & F1 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2 & w2 & [= <-] & B2 & F2 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3 & w3 & [= <-] & B3 & F3 & ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:YaqQ s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yaa hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in *;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq Qase.request_loop YBx,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(Qase.request_loop,en)=(None,u) /\evaluate(YBx,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(Qase.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfQ Qase.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u & Loop & Tail).
destruct(YbXG HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d & used & cap & next & _ & _ & _ & Bounds & Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA & _ & ByteA & _).
assert(AtU:reached QG.entry_call start YBx u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j & Small & State);exists j;split;[exact Small|].
apply(YbXH s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals & Keep).
assert(Top:Yo u next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(YaJ9 start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_ & BoLo & L & _).
enough(X:Yow start u bo arr pl rows n bs cell /\YYU start bo arr pl rows n bs cell raw stable rcs s1 u)
by exact(conj(proj1 X)(Yaij _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1(proj2 X))).
refine(YbSh start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top _ _ DomU ByteU _ _(proj1 V1)(proj1 St1)).
- destruct Bounds;lia.
- intros _;exact Alv.
- intros a _ Below _;exact(Keep a Below).
- intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YP _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
split;[refine(count_frame w3 _ 8 _(proj1 Vw))|refine(k_frame w3 _ Mw _(proj2 Vw))];exact Fr.
Qed.
End Walk.
Theorem request_vectors_kept input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YaFR start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaW b ->reached YaW b YiO s ->
evaluate(YiO,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->
Yj s bo 64=panSem.Word(n2w 0) ->Yow start s bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs s ->Yacd s bo arr ->
YvZ t bo arr 8 /\ Yow start t bo arr pl rows n bs cell /\YYU start bo arr pl rows n bs cell raw stable rcs s t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart.
pose proof(YAv input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yfde input ctxt s0 k high D U0 P0 Seeds)as Vectors.
destruct VecAt as(Places & first & Rfirst & CatFirst & Praw & Pstable & Prcs).
pose proof Places as(b1 & Rb & Pl & Ws & Bs & Sw & Low & SpPl & KeyLo & BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(YfZ start b b1(proj1 M)Rb0 Rb)as <-.
pose proof(YfZ start b first(proj1 M)Rb0 Rfirst)as <-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(YaH _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YqQ input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0 & _ & _ & _ & _ & Order & _ & Pl0 & _).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YE bs)+64<=w2n bo /\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1 & _ & PlB & _) & (idx & h & key & j & block & tab & _ & Sk & J1 & _ & _ & K1 & K2 & K3 & _) & _).
destruct(request_output_ancestor start s(proj1 M)At)as(out & Out & Site).
destruct(YoV input ctxt s0 k out YiO s D Out Site)as(bs0 & Bs0 & Ad).
rewrite Bs1 in Bs0;injection Bs0 as <-;rewrite Ad in Sk;injection Sk as <-.
split;[lia|exact PlB]. }
destruct Dim as(G1 & G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(YhmY _ _ _ _ _ _ _ _ _ _ _ _ Loop)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked
s t v At Run Cut(YbVz s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(Ct & St & Wt);[|exact(conj Ct(conj St Wt))].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx & Lx).
destruct(YabL start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out & Out & Site).
destruct(YaAc start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(YaH _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)
as(tx & lg & buf & dir & floor & target & _ & _ & _ & _ & _ & _ & Tg & _).
destruct(YbD6 start e target M Base AtC Tg)as(Al & Nibs).
destruct(Nibs _ _ Visit)as(nib & Nib & Lown).
destruct(YfB9 input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs
D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy & Ly & Vy).
split;[|exact Ly].
exact(conj Sy(Yaij _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)).
- intros q g w Vq Eq Tq Cq(Sq & Lq).
pose proof(Yn _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early & Join & Mark & Link & Refresh & Passed).
destruct(YaKl input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo
Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg & Gf).
split;[|split;[exact Sg|]].
+ destruct Cq as(idx & Bound & Out);exists idx;split;[exact Bound|].
exact(YUf g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(Ya8m q bo arr idx Out))).
+ refine(Yaij _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq _).
refine(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs _ Eq Tq Sq(proj1 Lq)).
destruct(Y4l q g w(YN _ _(proj1 M)_ _ Rq)Eq)as(target & Target).
destruct(Y9o input ctxt s0 k q high target D Rq Target
ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2 & B2 & Path2 & _).
pose proof(YfZ start b b2(proj1 M)Rb B2)as <-;exact Path2.
Qed.
End QdXY.

Module QdXZ.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt QdXY.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Strategy opaque[YrA sys_allowed].
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
 
Lemma tail_shape:Ygg=Seq YUc(Seq panLang.Skip(Seq YiW(Seq panLang.Skip(Seq YF0 Yz8)))).
Proof. vm_compute;reflexivity. Qed.
Definition plain_leaf(a:prog 64):bool:=match a with Assign _ _ _|panLang.Skip|panLang.Call(Some(None,None))_ _=>true|_=>false end.
 
Lemma past_leaf(a b:prog 64)(s e:S):plain_leaf a=true ->lreach(Seq a b)s YB8 e ->
exists w,evaluate(a,s)=(None,w) /\lreach b w YB8 e.
Proof.
intros Leaf R;destruct(Qd9.lreach_seq _ _ _ _ _ R)as[(E & _)|[L|X]];[vm_compute in E;discriminate E| |exact X].
exfalso;destruct(lreach_first _ _ _ _ L)as[(E & _)|(q & t & Edge & _)].
- revert Leaf;first[rewrite E|rewrite <-E];vm_compute;discriminate.
- destruct a;try discriminate Leaf;inversion Edge;subst;cbn[plain_leaf]in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x end;discriminate Leaf.
Qed.
Import QajY Qapu.
Theorem loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YcFK start(high+1) ->
YaFR start bo arr pl rows n bs cell raw stable rcs ->
reached QG.entry_call start YaW b ->reached YaW b Ygg last ->
Ya last(strlit "pl")pl ->
FLOOKUP(globals last)YaD=Some(ValWord nib) ->FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->
Yai8 start last bo arr pl rows n bs cell ->
YCR start bo arr pl rows n bs cell raw stable rcs last ->Yacd last bo arr ->
lreach Ygg last YB8 e ->high+1<=clock e ->
exists z,reached YaW b Yz8 z /\lreach Yz8 z YB8 e /\
YvZ z bo arr 8 /\Yow start z bo arr pl rows n bs cell /\YYU start bo arr pl rows n bs cell raw stable rcs last z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut.
pose proof VecAt as(Places & _).
pose proof Places as(b1 & _ & _ & _ & _ & Sw & Low & SpPl & KeyLo & BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YUc _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1 & E1 & W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2 & E2 & W2).
destruct(past_leaf YiW _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3 & E3 & W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4 & E4 & W4).
destruct(past_leaf YF0 _ _ _ ltac:(vm_compute;reflexivity)W4)as(z & E5 & W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as <-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as <-.
assert(T1:reached YaW b(Seq panLang.Skip(Seq YiW(Seq panLang.Skip(Seq YF0 Yz8))))s1)
by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaW b(Seq YiW(Seq panLang.Skip(Seq YF0 Yz8)))s1)
by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaW b(Seq panLang.Skip(Seq YF0 Yz8))s3)
by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaW b(Seq YF0 Yz8)s3)
by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaW b Yz8 z)
by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(YaH _ _ _ _(Yac _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YP _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YP _ _ _ _ E3 M1).
 
pose proof(YejW start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in *;exact(eq_trans(YeV(strlit "pl")(YUc,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YUc with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as <-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1 & G1).
assert(Keys1:forall key,List.In key(YaD::strlit "heap_ptr"::strlit "ws"::Yae true::Yhc) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaD::strlit "heap_ptr"::strlit "ws"::Yae true::Yhc))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(YaDF _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YYU start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(YcjB start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp & H & Lim & _).
refine(proj2(YbSh start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yo in *;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
 
assert(At3:reached QG.entry_call start YiW s1)
by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_ & (i2 & h2 & k2 & l2 & o2 & t2 & _ & _ & _ & _ & _ & _ & _ & G2 & _) & _);lia. }
destruct(Ycdx start s1 bo arr pl rows n bs cell ArrLo(YaDF _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_ & Cat48 & Cat56).
destruct(Yd5r input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low
Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3 & Z3 & _).
assert(Count3:Yai8 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(Yaij _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(YaDF _ _ _ _ _ _ _ _ _ Q3)as State3.
 
assert(Pos:clock s3<>0)by exact(YkY _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbI _ _ _ _ _ Run5 Logic.I)as(vs & pc & ls & rt & v & y & Vals & Look & Body & _ & Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(YiO,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps & rt0 & Fn);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in *.
assert(Path:reached YaW b YiO en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(YcE6 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE & StepE).
pose proof(Yaij _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Yacd en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(request_vectors_kept input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy
(proj2 Count3)StateE(proj1 StepE)ApartE)as(CountY & StateY & StepY).
pose proof(Yaij _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YP _ _ _ _ Body M3).
destruct(YcE6 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ & StepZ).
exists z;split;[exact T5|split;[exact W5|split;[rewrite Ez;exact(Qapu.counted_same bo arr y _ 8 eq_refl eq_refl eq_refl eq_refl CountY)|split;[exact StateZ|]]]].
exact(Yaij _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ).
Qed.
End QdXZ.

Module QdX0.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QdXZ.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


 
Definition bloom_binding(p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "bloom")|_=>false end.
Example bloom_binding_writers:forallb(YaE bloom_binding Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example Yd1B:YBT Ygg=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yia4 input ctxt s0 k high b last e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->YcFK start(high+1) ->
Ygw start ->
(forall b,reached QG.entry_call start YaW b ->YlA YaW b(YiJ start)YagU) ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YaNN start entry) ->
Yd6W start ->YcrX start(high+1) ->
reached QG.entry_call start YaW b ->reached YaW b Ygg last ->
lreach Ygg last YB8 e ->high+1<=clock e ->
exists bo idx he,reached QG.entry_call start YB8 e /\Yo e he /\w2n he<=w2n Yy /\
FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\ w2n bo+88<=w2n he /\ w2n idx<=8 /\ Yj e bo 64=panSem.Word idx /\
w2n YF<=w2n bo /\ Y0q start(bo+n2w 64)%w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(YaH _ _ _ _(Yac _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo & arr & pl & rows & n & bs & c & raw & stable & rcs & nib & data & m & cap & VecAt & Pl & Nib & Nib0 & NibC & NibPl & Count & Loop & Apart & Rows).
destruct(loop_tail_to_requests input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Way Cut)
as(z & Rz & Wz & Small & Req & Step).
pose proof Step as(Lz & Kz).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl & Hl & Raw & RawLo & ((V0 & V8 & V16) & Pos & Fit & Room & Lim) & Each).
assert(Hz:exists hz,Yo z hz).
{ destruct(Yb3c _ _ _ _ _ _ _ _ _ _ _ z Lz)as(? & ? & ? & ? & ? & ? & h & Hh & _);exists h;exact Hh. }
destruct Hz as(hz & Hz).
destruct(YgTA input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Wz)as(Ae & (he & He & Hze & Le) & Rec & Area).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(Yo8 bloom_binding Ygg last e YB8(w2n hl)bloom_binding_writers(proj1 Ml)Yd1B _(Yac _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1 & H1 & Lo & _);unfold Yo in He;rewrite He in H1;injection H1 as <-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd & rn & rc & sd & sn & sc & _ & _ & _ & top & _ & (_ & (_ & (idx & hj & kj & lj & bj & tj & _ & _ & _ & _ & _ & _ & _ & Gj & (B & _) & _) & _) & _) & _) & _);exact(conj B Gj). }
destruct BoL as(BoL & BoArr).
destruct Small as(idx & Bound & hp & buf & bs1 & tab & PhRay & _ & _ & FitBo & (_ & _ & (ptr & Hptr & Lptr & _) & Fields) & _).
unfold Yo in Hz;rewrite Hz in Hptr;injection Hptr as <-.
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_ & _ & Cell).
exists bo,idx,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yam _ _(proj1 block_output_name_checked)Ygg last YB8 e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Way)));exact BoL. }
split;[lia|split;[exact Bound|]].
split.
{ unfold Yj in *;rewrite Rec;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(proj1 VecAt)as(b1 & _ & _ & _ & _ & Sw & Low & _ & _ & BoLo).
assert(KeyNow:FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs)).
{ destruct Lz as((rd & rn & rc & sd & sn & sc & _ & _ & _ & top & _ & (_ & Cat & _) & _) & _);exact(proj1(proj1 Cat)). }
split;[lia|].
refine(Yfvt input ctxt s0 k z bs _ D(Yn _ _ _ _ _ _ Rb Rz)KeyNow _).
rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QdX0.

Module QdX1.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Parameters.
Import Qa7O Qcfi QbJi Qbeh Qa84 Qh4.
Lemma Yd9b key size q(s e:S)hp:w2n(n2w size:word 64)=size ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
lreach(YapY key size q)s Y41 e ->
exists u,lreach(YapY key size q)s q u /\lreach q u Y41 e /\mapped u /\Ya u(strlit key)hp /\
memory u=memory s /\Yo u(Yaa hp(n2w size)) /\
w2n hp+size<=w2n(Yaa hp(n2w size)) /\w2n(Yaa hp(n2w size))<=w2n Yy.
Proof.
intros Off M Hp Cap Path;pose proof(proj1 M)as C.
destruct(QjK.Yhi _ _ _ _ _ _ _ _ Path)as[(Bad & _)|(body & ls & rt & val & z & Entry & Run & Shape & Srt & Rest)];[discriminate Bad|].
assert(A:extra.OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
destruct(YpR s _ _ _ _ _ _ _ _ _ C Yet Entry A)as(-> & ->).
pose proof(YP _ _ _ _ Run M)as Mz.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val C eq_refl Run)as(ptr & P & Space & Limit & -> & Mem & G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as <-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|exact Shape|exact Srt]]|].
split;[exact Rest|split;[exact Mz|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|split;[specialize(Space Cap);rewrite Off in Space;exact Space|exact Limit]]]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition YfTG:=match QaD3.withdrawal_root_allocation with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q | _=>panLang.Skip end.
Definition wa:exp 64:=Var Global(strlit "wd_rlp_slices").
Definition wb:exp 64:=panLang.Load One(Op asm.Add[loc "pl";Const(n2w 56)]).
Definition trie:=YaFW[wa;wb;loc "wroot"].
Lemma YlOz:QaD3.withdrawal_root_allocation=YapY "wroot" 32(Seq trie(YapY "rqh" 32(Seq Y41 YfTG))).
Proof. vm_compute;reflexivity. Qed.
Definition seek:=QjK.hasc(strlit "compute_requests_hash").
Lemma Ygrv a b(s e:S):seek a=false ->lreach(Seq a b)s Y41 e ->
exists w,evaluate(a,s)=(None,w) /\ lreach b w Y41 e.
Proof.
intros Off Path;destruct(Qd9.lreach_seq _ _ _ _ _ Path)as[(Eq & _)|[L|X]];[discriminate Eq| |exact X].
exfalso;unfold seek in Off;rewrite(QjK.YeH4(strlit "compute_requests_hash")_ _ _ _ L ltac:(vm_compute;reflexivity))in Off;discriminate.
Qed.
Lemma Yi0o(s e:S):lreach(Seq Y41 YfTG)s Y41 e ->e=s.
Proof.
intro Path;destruct(Qd9.lreach_seq _ _ _ _ _ Path)as[(Eq & _)|[L|(w & _ & R)]];[discriminate Eq| |].
- destruct(lreach_first _ _ _ _ L)as[(_ & A)|(q & t & Edge & _)];[congruence|inversion Edge].
- pose proof(QjK.YeH4(strlit "compute_requests_hash")_ _ _ _ R ltac:(vm_compute;reflexivity))as Bad;vm_compute in Bad;discriminate.
Qed.
Lemma YhMr:floor_ok YyD=true.
Proof. vm_compute;reflexivity. Qed.
Import QbJi Qbeh Qa84 Qh4 Qa7O Qcfi.
Theorem Yi0B input ctxt s0 k(s e:S)hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygw start ->
(forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YaNN start entry) ->
reached QG.entry_call start YB8 s ->lreach YB8 s Y41 e ->
Yo s hp ->w2n hp<=w2n Yy ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->
Y0q start a ->memory e a=memory s a.
Proof.
intros D start Pairs Inputs At Path H Cap Low High Key.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct final_execution_builder_shapes as(_ & _ & Shape).
rewrite Shape in At,Path.
destruct(Yd9b "bloom" 256 _ s e hp eq_refl Ms H Cap Path)as(u & U & Wu & Mu & Out & Mem & Hu & Du & Lu).
destruct(Ygrv YyD _ _ _ eq_refl Wu)as(z & Bloom & Wz).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ U))as Au.
assert(B:reached QG.entry_call start YyD u)by(eapply reached_child;[exact Au|apply seq_left_run]).
set(F:=Yhrw(fun x=>x=a)(memory s)).
assert(Phys:w2n Yy<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(HeldZ:holds F(memory z)).
{ refine(YfVs start u z(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))hp(Yaa hp(n2w 256))F M Base B Out Hu Lu ltac:(lia)_ _ Bloom).
- intros x Cx;change(x=a)in Cx;subst x;lia.
- rewrite Mem;intros x _;reflexivity. }
assert(Az:reached QG.entry_call start QaD3.withdrawal_root_allocation z)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Bloom]).
pose proof(YP _ _ _ _ Bloom Mu)as Mz.
assert(HU:has_heap u)by(exists 0,(Yaa hp(n2w 256));split;[exact Hu|lia]).
destruct(Yip YyD u z None YhMr Mu HU Bloom eq_refl)as(R & l & hz & Hz & _ & Lz).
rewrite(YD9 u _ Hu Lu),(YD9 z _ Hz Lz)in R.
rewrite YlOz in Az,Wz.
destruct(Yd9b "wroot" 32 _ z e hz eq_refl Mz Hz Lz Wz)as(w & Pw & Ww & Mw & Ow & Memw & Hw & Dw & Lw).
destruct(Ygrv trie _ _ _ eq_refl Ww)as(t & Build & Wt).
pose proof(Yn _ _ _ _ _ _ Az(Yac _ _ _ _ Pw))as Aw.
assert(Ac:reached QG.entry_call start trie w)by(eapply reached_child;[exact Aw|apply seq_left_run]).
destruct(Ydup input ctxt s0 k w t wa wb(strlit "wroot")hz(Yaa hz(n2w 32))F D Pairs Ac)as(Ht & Pt).
- intros ls Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ow.
- exact Hw.
- pose proof(w2n_lt(Yaa hz(n2w 32)));lia.
- intros x Cx;change(x=a)in Cx;subst x;split;[exact Low|split;[lia|split;[exact Key|left;lia]]].
- rewrite Memw;exact HeldZ.
- exact Build.
- destruct(Yd9b "rqh" 32 _ t e(Yaa hz(n2w 32))eq_refl(YP _ _ _ _ Build Mw)Pt Lw Wt)as(y & _ & Wy & _ & _ & Memy & _).
rewrite(Yi0o _ _ Wy),Memy;exact(Ht a eq_refl).
Qed.
End QdX1.

Module QdX2.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Qa5l.
Import QTe.












Import Qaf.
Import Qcy QbG QbH.
Import Qld QJq.
Import Qhn QAd.
Import Qa5 QaE Qcz Qjy Qap QbE Qce QaZ Qsm Qnb.
Import Qbj1.
Import QcY.




Import QZc.
Import QXt QsH.
Import QbbY QbhH Qao QU Qac.
Import QaYD QaIi QbfJ QzX QbhI.
Import Qa78.


Import Qa35.
Import Qbla QbfK.


Import Qbjw Qo5 QDv.
Import QiN Qok QFR Qagc.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.

Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Qbc8 Qa9m QaWG.
Import QaMN.
Import QlP Qbjt QaYC QbhJ.
Import Qxd Qgi Qgl QO1 QhM QkJ QmQ QC8 QaN Qwr Qaa Qa3 QbSc QbR9 QbJi Qa7O.
Import Qaww QaYc QasQ QbY Qbal QbEQ Qb0B Qb0C Qb0D.
Import QaH Qay.

Local Opaque evaluate Yi guestAst source_work.
Import Qcd8 Qcfi QcSi QdX0 QdX1.
Import Qczo.
Theorem YicF d:2<=d ->covered_exit_facts_late d ->Yjj Y41 YbHF.
Proof.
intros Two Exits;refine(YcjK d _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ YaIa(YaI _ _ Yf7 Exits)))).
intros input ctxt s0 k(D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(Ycfp input ctxt s0 k D Sites Entries)as Inputs.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(Yi0j start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ya5H d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaH _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Yia4 input ctxt s0 k 1 b last e D U1 P1 Seeds(Yde3 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>YdEc start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo & idx & he & Ae & He & Le & Bo & Bound & Small & Cell & Low & Key).
assert(Bs:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo)).
{ pose proof(path_mapped _ _ _ _ M Ae)as Me.
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)YB8 e Y41 s(proj1 Me)ltac:(vm_compute;reflexivity)(Yac _ _ _ _ Rest)));exact Bo. }
refine(hash_entry s bo idx Ms Bs _ Small r t j E Ok W).
unfold Yj in *;refine(eq_trans(Yi0B input ctxt s0 k e s he(bo+n2w 64)%w D Sites Inputs Ae Rest He Le _ _ Key)Cell);
rewrite Yq by(pose proof(w2n_lt he);lia);lia.
Qed.
End QdX2.

Module QdX3.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN QGV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.


Import Qbvd Q1c Qkr Qavt.
Import QbQG.
Eval vm_compute in Yalo.
Lemma topic_round_budget F:@Ycm F YI Y6P 51000.
Proof.
refine(Yta F Yayy 4 _[]_(YcaQ F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold Yayy;let b:=eval vm_compute in Y6P in change Y6P with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in Yalo in change Yalo with n in *;unfold after in *;lia.
Qed.
End QdX3.

Module QdX4.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN QGV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.


Import Qbvd Q1c Qkr Qavt.
Import QbQG Qbal Qi2 QoY QNP.
Import Qddg Qddh QaY Qaww Qdf QaP Qav Qd3 QaM QM9.

Definition ptr {F}(s:state 64 F)row:=QbA.Y8(memory s)row 8.
Lemma topic_read_progress {F}(s t:state 64 F)out row j:
mapped s ->Ya s(strlit "log")row ->Ya s(strlit "out")out ->Ya s(strlit "j")(n2w j) ->
inside(ptr s row)(32*j) ->evaluate(Y6P,s)=(None,t) ->
inside(ptr s row)(32*(j+1)).
Proof.
intros M L O J Bound Run.
destruct(Ya3 _ _ _ _ Run)as(mid & Call & _).
apply Yhio;[exact Bound|].
apply(YgMS s mid out YbRJ M Call O).
destruct(eval s YbRJ)as[v|]eqn:E;[rewrite(Yhip s row j v L J E);reflexivity|].
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & _).
change(OPT_MMAP(eval s)[Var Local(strlit "out");YbRJ;Const(n2w 32)]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "out"))=Some(ValWord out))in O;rewrite O,E in Args;discriminate Args.
Qed.
Import Qczn.
Import QdX3.
Lemma block_topic_walk {F}(s:state 64 F)hp out st pad front row:
YP7 s hp out st pad front ->Ya s(strlit "log")row ->Ya s(strlit "j")(n2w 0) ->
YrF front out(row+n2w 8)%w ->Qdx.YbV s YdcR 49590000000000.
Proof.
intros Setup L J Safe r t k Run Good W.
set(I:=fun(x:state 64 F)d=>YP7 x hp out st pad front /\Ya x(strlit "log")row /\
exists j,Ya x(strlit "j")(n2w j) /\inside(ptr x row)(32*j) /\j+d=972030000).
assert(Base:I s 972030000)by(exact(conj Setup(conj L(ex_intro _ 0(conj J(conj(or_introl eq_refl)eq_refl)))))).
eapply N.le_trans;[refine(YnI YI(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y6P I 51000 _ _ _ _ _ Base Run Good k W)|vm_compute;discriminate].
intros x d flag res y(Sx & Lx & j & Jx & Range & Rem)G Nz Tick B Ok.
assert(Max:j<972030000)by(destruct Range as[Zero|(Lo & Z)];[lia|unfold YRR in Lo;unfold YcQ in Z;lia]).
split;[intros h;exact(topic_round_budget F(dec_clock x)res y h(proj1 Sx)B Ok)|].
destruct res as[v|];[pose proof(YfQ Y6P eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Yhiq(dec_clock x)y hp out st pad front Sx B)as(Sy & Keep).
pose proof(topic_read_progress(dec_clock x)y out row j(proj1 Sx)Lx(proj1(proj2 Sx))Jx Range B)as Next.
exists(d-1);split;[lia|split;[exact Sy|split]].
- unfold Ya;rewrite(Ybl(strlit "log")Y6P eq_refl _ _ _ B Logic.I);exact Lx.
- exists(j+1);split.
+ pose proof(YhS(strlit "j")Y6P 1 eq_refl(dec_clock x)(n2w j)Jx)as Inc.
rewrite B,word_add_n2w in Inc;exact Inc.
+ split;[unfold ptr,QbA.Y8;rewrite Keep by exact Safe;exact Next|lia].
Qed.
End QdX4.

Module QdX5.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp QaBN QGV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y4P.


Import Qbvd Q1c Qkr Qavt.
Import QbQG QM9.
Import Qbmn Qbal Qczn QdX4 Qaww QaYc Qav QasQ QaKp.
Theorem one_block_row {F}(s:state 64 F)hp out st pad front data i:
YP7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
YrF front out(Yu2 s data i+n2w 8)%w ->
Qdx.YbV s bloom_log_row 49600000000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work YaZB(1+(49590000000000+4))).
assert(B:Qdx.YbV s(Dec(strlit "log")One YczY(Seq YaFe YaZB))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YVM;intros v V.
apply Yze;[intros r t j;apply(YdgX F);exact M|].
intros u Run;pose proof(YP _ _ _ _ Run M)as Mu.
unfold k;apply YVM;intros n N z[= <-].
pose proof(Ycg0 s data i v P I V)as ->.
set(row:=Yu2 s data i)in *;set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Sb:YP7 b hp out st pad front).
{ destruct Setup as(Ms & O & Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(YfnG b u hp out st pad front Sb Run))as Su.
assert(L:Ya u(strlit "log")row).
{ destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply Yze.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+ destruct Su as(M1 & O & Rest);split;[exact M1|split;[|exact Rest]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdX5.

Module QdX6.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.
Import QbEQ QdX5.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
YP7 s hp out st pad front /\ YaFJ s logs(YrF front out) /\
YmO s logs=n /\ Ya s(strlit "p")(Yn6 s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n /\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:
block_row_inv s hp out st pad front logs n n ->
Qdx.YbV s rows(YI rows+(YI rows+49600000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(YnI YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row
(fun s fuel=>block_row_inv s hp out st pad front logs n fuel)49600000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup & Layout & Len & P & Nn & i & Le & I & ->)G NZ Live B Ok.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(YaVf x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YaEj in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
split.
- intros h Work;exact(one_block_row(dec_clock x)hp out st pad front(Yn6 x logs)i Setup P I(proj2(Cells i L))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YdT0(dec_clock x)u hp out st pad front Setup B)as(Su & Keep).
pose proof(YcI5 x u logs _ Layout Keep)as LayoutU.
assert(Cn:YmO u logs=YmO x logs)by(unfold YmO,QbA.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yn6 u logs=Yn6 x logs)by(unfold Yn6,QbA.Y8;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybl(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybl(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhS(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite <-word_add_n2w;exact Next.
Qed.
End QdX6.

Module QdX7.
Import QaO3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qa0 Qayh Qdl Qik Qav QcJ QfZ Qfk.
Import QMr Q2I.
Import Parameters.

Import Qagp QaKx Qaeb QaY QMr Q2I.
Import QaKa QaLF Qex.
Import QaC QaD4 QaLG QaIG Qvy.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaMO Qdf QaP Qav QaX Qak.
Import ast.
Import Qad QaWE QawG QaGs Qae Qavp Qw3 Qff QbY QaL Qa0 Qag Qpi.
Import QaYE QlM Qah Qjr.
Import QaZP Qne.
Import Qavt QaU9.

Import QaWF Qbn8 QaTp QaEN QazQ QaKp.


Import Qaww QaYc QasQ Qbmn Qav.


Import Qbal Qex.
Import QbVc Qb3 Qiu QaP Qd3 Qdf Qay QaH.
Local Abbreviation row:=Qavt.bloom_log_row.
Local Abbreviation rows:=Qavt.bloom_rows.

Import QcdX QM9 Qdx QoY Qyy QNp QaBN Qbvd Qi2.
Import QbEQ QdX6 Qcy9.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YP7 s hp out st pad front ->Ya s(strlit "logs")logs ->YaFJ s logs(YrF front out) ->
YmO s logs<=31457280 ->
Qdx.YbV s(Yh guestFn_logs_bloom)1561000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=1561000000000000000000-2000000).
assert(Q:Qdx.YbV s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yze;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YNX s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(YP _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:YaFJ u logs(YrF front out)).
{ refine(YcI5 s u _ _ Data _);intros a(_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:YmO u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_ & (_ & [Lo|Lo]) & _);apply Keep;[left;exact Lo|right;lia]. }
unfold YmO,QbA.Y8 in Count|-*;rewrite Q;exact Count. }
apply YVM;intros n Nv p Pv i[= <-].
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc u _ _(n2w 8)Lu)(QbA.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qay3.loaded_word _ _ _ _ _(Ybc d _ _(n2w 0)Ld)(QbA.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yn6 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yn6 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(YmO u logs)(YmO u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:YbY u st pad front)by(unfold YbY;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YmO;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yze rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YP _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdX7.

Module QdX8.
Import Qac4.
Import Q0S QE4.
Import QYY.
Import Qac.
Import QAk.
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
Import Qbx QcH QE4 QbM Qew Qas Qyv QT Qah QcD QbC Qagz QQ QahL Qaf QJ Qzi Qix QG QazM Qaz QsV QtB QrX QqW Qabe Qeu.
Import Q0u.
Import Q3d QayU Qn8 QnP QpL Qad.
Import QYJ Qa4 Q0S.
Import QaHF QacQ QaA Qae QvM QalG Qvu.
Import QPO QZu QYS QZl QuY Qlq Qmr QSk QRF QUD Q7e QIg QtA QKL.
Import Qbb QMQ Qa9 Qx6 QTr QN QPz Qare QaO Qcb QbW.
Import Qahu QWn QCo Qxh QwS QwY Q7c QdU Qes QaR Qar.
Import Qc4.
Import QCI.
Import QsT QaBc QaB6 Qaso QaCT QaGH QawV QtG Qab7 QRL Qaie Q3X QazS QaCV Qaig QaXl Qasq.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import QOy QOs.
Import QWD QNu.
Import QnP.
Import QuV.
Import QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qzi QCI QvM QMP QbA.
Import QUv.
Import QWq QWr Qxh QCo.
Import QKM.
Import QVY Qo7.
Import QKY.
Import Quz QqH QdL QgK QBG Qr6 Qye Qta Qyo QAt QwS QqW.



Import QNX QTK QU0 Qix QqU Qes.


Import QHk QUW QVL QUj.
Import QUF QW5.
Import QTL.
Import QQD QQT QUE QSl QTY.
Import QaA QRO QE4 QVV Qyv QbC QGa Qvv QAk QwY Qa6 QlT QD3 QWf QEO QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0.
Import QT0.
Import QXs QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q3d.


Import Qyn.
Import Q46.

Import QMQ.
Import QdM.

Import Q6w.
Import Q6v QPz.

Import Qx6.
Import Qus QF9 QaR.
Import Q6x Q2c QZU Qig.
Import Q6H.
Import QYJ Qaf7 QahN QVX QLg Q7e QIg Qi4.
Import QaqZ Qac4 Qasn Qap9 Qar9 QacQ QRj.
Import QWs QME QaoR QabC Qfn Q0S.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv QPc QOK Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.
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
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA QaL.
Import QtO QT Qah QU Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 Qgp Qlq Qn2 QdJ QeU QhA Qeu Q17 QfS QPu QP9 Q1J.
Import QYA Q4l.
Import QsX Q4y QiI Qva QcH Qmu QjS Qd2 Qa4 QhW.

Import QM4 QQr Qap3 QajY QnZ Qfy QaIj Qapu QdU Qbm Qb7 Qn7 Qos QXe QlH.

Import Qajk QazP Qaxd QazO.

Import QaAW.
Import QaPy QaI0 QaKR QaHH Qawe QSF QOj QFd QVy.
Import QaQa Q0u QaoG.
Import QasE QaqD QRF QSk QtA Qaj4 QyA Qn8 QaG QKL.
Import QYX.
Import QWn.
Import QaCT QaUN QaT4 QaWn QaQP Q3W Q3x QaC9 QeW QPA Qrk Qg6.
Import QajG.
Import QawV Qaso QaB6 QaBc QsT Qaaa QVh QEm Qrg QqJ QPO QZu Qrh Q7c QLT QYY QbX.
Import QNj.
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
Import alignment.
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QAS QaZa QZC Qbx Qab QdJ QbM.
Local Opaque evaluate guestAst.
Import QAS QeW Qew QxM QQ Qae QsT Q1K Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Local Opaque evaluate Yi guestAst.
Import Qauw.
Import QmF.
Import QAc QbW Qar Qcb QdL.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QSZ Q0y QeW Qa8 Qb4 Qba Qbk QaU Qch Qiw QjH Qmv Q5D QhV QiO Qlj Qez Qav QaM.
Import Qabu Qabl QcX Qos Qf3 QeR QdY QaO Qnt Qaz QaD Qa6 Qby Qas Qb9 QDM Qar QaA QaT Qng Qeu Qgr Qae Qnu Qh5 Q9H Qag Qig QDP Qac.
Import QYI.
Import Qbx.
Import Qax Qbz Qbi QLK.
Import Q6y QacR QvH QK3 QKN Q64 QKp QK4 Qab8 Qbo QZ QAs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QYe Qaa4 QBZ Qcm QaS Qacx Q90 QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qadq Qabm QafH QadY QafU QafI Qagn Qafn Qag3 Qag4 Qahx Qaga Qah4 Q86 Qai4 QaeC Q73 QafV QajN QadJ QaaG Qatg QavY Q6S.
Import QaY QNt.
Import QbY QaW Qapw QaM Qkg.

Import Q6S Qai5 QavD QaA6 Qqa QaI QIY QfB Qdg Qac.
Import QaNF QaOi QaOR.
Import Qau QaPA.
Import QgA.
Import QmF QlV Qt8 QxB QxS Qtb QSb QcU QaA QlT QbA Qa9 QN.
Import QfR Qb5 Qazv Qbn.
Import Qew.
Import QbC QqH.
Import QdL Q3V.
Import QKP Qta QauJ QKB Q1A Qauc QLL Qako QabD Qaif Qaiv Qvu QrX.
Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QSa Qait.
Import Qans.
Import Q7y.
Import QaDD Qeu QaT QaO QtB QbY Qan.
Import Qaj5 Qant QjH.
Import Qbl Qa8.
Import Q0h.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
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
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW QjG.
Import QNX Qrh QTK QU0 QdU QqU Qes Qd2 QcX.
Import QlH.
Import QDz Qbx Qva QeU QgC QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO QaG.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QXs Qbf QZm.
Import Q5q Qdj.
Import QXx QUG Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa QaR.
Import QQa QPO Q3V Q8B Qh5 Qi4 QI5 QqJ QsT Q0u.
Import QdY Qg6 QeR.
Import QajM Qac.
Import QLL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QQa QKP Qait.
Import Qans QXx QI5 Qad.
Import QaGJ.
Import Q7y.
Import QCv Qan QbY.
Import Qaj5 Qant.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Open Scope N_scope.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QCn QagS QG8 Q1A Qt8 Qafb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qafo Qago Qaiv QabD Qaif Qari Q6J QabR Qab9 Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Import QbJ.
Import Qi4.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Import QCn Qtb QxS Qt8 QxB Qai6 QavE QeW QcH QdM QLT Qb4 QOa Qn7.
Open Scope N_scope.
Import Qtp Qe9 QeB Qeb.
Import Qali QaI2 QX6 Qk1 QtG QRL Q3X Qcm QOo Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaAt QCn Qtb QWt Qali.
Import QakK QWj Qk1 QQw QUw QMw QaKn Qdh Qlz QVe Qo4 QNe Qew Qcx QLf Qagm QafC Qtp Qvq QtG Qdm Qej QaU Qb7 Qab QQ.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA QOj Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qnw Qmr QLR QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim QPA.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq Qn2 QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.

Import QRL Qdj.
Import Qb7 QM2 Qmb QjX Qc1 QG6 Qwp QtO QL8 QrZ Qty.
Import QtG Q1K Qaie.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Import Qaz.
Import Qjj.
Import QbO.
Import Qcu.
Import Qf1.
Import QfC.
Import Qrh.
Import Qtb.
Import Qcm.
Import QcT.
Import QfG.
Import QcP.
Import Qwk.
Import QeH.
Import Qew.
Import QhX.
Import Qb2.
Import Qe9.
Import Q1P.
Import QMI.
Import QMH.
Import Qqh.
Open Scope N_scope.
Import Qaq Qak QY Qb7 QM4 QQr.
Import QXF QcN QJa QiK QvY QjH Qyb.
Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import QDU QZF QgA Qly QfB.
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
Import Qaf Qaj QRo QN8 Qcw QQc QJF QNm QdP Qd9 Ql7 QJ Qao Qa3 QU QG QQ QN QT Qaa Qau Qai QdC QcB Qae Qad QeS Qat QRn.
Import QFT QbB Qch QbR Qqz QaJ QaF Qak QY Qan QbG Qbi QgF Qah QZ.
Import QPR Qb0 Qam QA4.
Import QRq QRZ QjZ Qab QRC QbY QlL.
Import Qei QOM Qti QcG Qw8 QPX QSe Qct QcI QaS QPw QOi Qfo.
Import QNy Qgk QRI QRD QaM Qac.
Import QeP QSs QSW QSt Qoa QqT QRy QPU QRp QeF.
Import Qtr QEY Qwl QBy Qc7 Qbd.
Import QVM QTd QOl QrA QfB QOq Qqq QSo.
Import QUU QQh QwR.
Import QVr QVF QM6 QaI Qdu.
Import QWc QaC Qol Qvy.
Import QaY QbN.
Import QNt Qdf QcJ Qax.
Import Qbz.
Import QWU QYK QDU QIY QaL.
Import QVw QVp QTt QY5 Qkg.
Import QLK QU6 QXw QBR QWT QjH Qbu ProtectedGlobal Qa2 Qbt QYw QYZ Qbg Qb7.
Import QU7 QLD.
Import HostMemory.
Import QW3 Qah.
Import QY6.
Import QYn QZV Qaq Qar QeW QcX QwL QDN QZD QmA Qpv Qn7 QBR QYl QjO.
Import QaA QVT Qb9 QTB Qas QDp QCT QaD QPV QeR QKp QZQ Q0s QUf QvH Qh5 Qie QXG QaG QQ3 Qnt QaT Qcd Qag Q1L Q0X QKN QIr QbL QaB Qht QbZ QsS Q1X QK4 Qe4 Qbs Qbo Qvr QYd QPl QVU Qnq QdL Qc2 QL2 QfY Qnu QaR QoD QHF QK3 Q1Y Q1z Qiw QOp Q1Z Q0i Qa8 Q1M Q12 ReceiptHistoryRelocationStep QZt ReceiptHistoryCoveredDestroy Qa6 QRu QDM QS6 Qi7 Qbf Qv3 QJz Qba Qu5 Qkh QdI QbC QaK QcO QaW Q0g QUl QVf QY2 Qlv Q0r QcU QhK Qih QdZ QcC QhC QfR QbT Qdp QgD QAv QY7 Qic QWd QAy Qf8 QP5 Qdl QVN Q0U Qub Q1a Q0G QVH QYy Q1n Q1b Q1q QSb Q2F QxB Qt8 QxS QX2 QPN QqG.
Import alignment.
Import panLang.
Import QMN.

Open Scope N_scope.
Import Q2g Q2u Q2d Q1U QZv QA9 Q1I QAG QPQ QXf Q2e QXY Q1G QRH Qzn Q1V QYR Qd1 Qbv Qbr QaV Qbe Qbw QKB QZ7 QDf.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q2Z Q3e QM7 Q0f Qzg QpB QCv Qdv Qbk Qs2 QCm Qs0.
Import panLang.
Import Q3l Q2t.
Import panLang.
Import QvC Qcx Q1T QcH QRP QQ0 QLS QOH Q2b QBS QMJ QbK QSY QMq QuT QNo QQR QVg QQ5 QCk QjU Qec Qof Qsh QK9 Qno Q0H QRz Qiu QP3 QmN QRh QOS QPm QHq QV5 QIy QD6 QrE QGI Qy5 Q2v QXJ QHW Q13 QXK QSw QRG QYf Q4d Qb5.
Import QG8 Qtp QJO QNe Q2U Qe3 Qfd Qb4 Qlz Qbn Qdm QWt Qt6 QsX QjX QdD Qc1 QtO QmI Qty Qxb QNF QJe.
Import alist.
Import Qd5 Qav Qc0 Qdh Qej Qmd Qn4 QMw QQM QLf Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qago Qauc Qtb QxS Qew QfB.
Import Qms.
Import Qafo Qab9 QaKU QCn QLL Qk1 Qvq QWj QKP Qec.

Import Qa7y QabD QaUP Qasp QaKT Qahz QaAt Q6J QabR Qahy Qali Qt8 QxB Qai6 Qab7 Qajy.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaVH Qa2k QaLA QbdX.
Import Qa3t.
Import QaMx.

Import Qa2h Qahy QxB QiI Qrh QRG QYf QLT QxS Qa8N Qahz.
Import Qaig QaFb QaHL QavF QaNH.
Import QpR Qa8D QaWH Qmd Qpo Qpr QhV Qaie.


Import QN QT QJ Qaf QaM Qd8 Qah QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav QQ.
Import Qaa QbH Qc0 QfA Qdb QeA Qbz Qa8 Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.

Import Qase QrZ Qaw.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import Qapu.
Import QaLn Qan QY.
Import Qf9 QiB Qct Qty QaN5 Qck.

Import Qlz Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo QvY QaFj Qap3 QajY Qk1 Qajy Q3X Qapi QRL QaFt Qec QET Qa0y QaYh QX6.
Import Qfa QgF Qbk QaU.
Import QaZo Qa0z Qbg9.
Import QawV QEm Qrg.
Import Qb2 QpX QiO Qwq QaVB.

Import Qc4 QgD Qf3 QbR Qew QAp QaIV QaGy QaIU QaU7 Qa1c Qb7 QaQH Qal9 QN9 Qdj Qa0 Qcs Qa4H QYA QvC QeW Qa1l Qmr Qlq QaXa QjX Qcb QcC QVh.
Import QtG QsT Q1K Qbcn QaPv QdM QqJ QaPw.
Import QaY8.
Import Qa16.
Import QbdR.

Import QaKX QaGH Qaso QaUe QbkE Qbhh Qboo Qbmt Qbvj QbEP.
Local Opaque evaluate Yi guestAst.

Import QaJ8 Qat QaeJ.
Import QaMx QaLA Qa3 QaD3 Qb0 QrZ.

Import Qbeh QN8 QaAc QaMN QHc Qbk QaU QkF QwD QtE QeP Qa4R QcB QaS.

Import Qbvk Qa84 QPx Qa5k Qjb QbV QOd Qax QcG Qd8 QcI Qdg Qct.


Import Qa5l.
Import QTe.












Import Qaf.
Import Qcy QbG QbH.
Import Qld QJq.
Import Qhn QAd.
Import Qa5 QaE Qcz Qjy Qap QbE Qce QaZ Qsm Qnb.
Import Qbj1.
Import QcY.




Import QZc.
Import QXt QsH.
Import QbbY QbhH Qao QU Qac.
Import QaYD QaIi QbfJ QzX QbhI.
Import Qa78.


Import Qa35.
Import Qbla QbfK.


Import Qbjw Qo5 QDv.
Import QiN Qok QFR Qagc.

Import QaA1.
Import QaUp Qau QdC QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS.

Import Q4C QaXL Qji Qlg QA3 Qai QaQ QbK.
Import Qjw Qcc Qek Qbh.
Import QQ QG QT QN QJ Qaj Qkq Qkx Qi1 QcB Qq1 QYD Q5s Q6p QyG Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.

Import Qxx Qp2 QzD.
Import QRs QkS QaTI.
Import Qbc8 Qa9m QaWG.
Import QaMN.
Import QlP Qbjt QaYC QbhJ.
Import Qxd Qgi Qgl QO1 QhM QkJ QmQ QC8 QaN Qwr Qaa Qa3 QbSc QbR9 QbJi Qa7O.
Import Qaww QaYc QasQ QbY Qbal QbEQ Qb0B Qb0C Qb0D.
Import QaH Qay.

Local Opaque evaluate Yi guestAst source_work.
 
Import QdX7.
Definition bloom_price:N:=1561000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCB(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCB p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=YyD /\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt /\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI YyD+bloom_price.
Lemma call_quote:Qb6.normal_quote_using(fun _ _=>None)bloom_only YyD=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YbcU(at_call s)YCB _(fun _ _=>None)bloom_only _ YyD bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls & rt & En & ->)]Step.
+ right;unfold YyD,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+ exfalso;destruct En as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as <-|discriminate Q].
destruct V as[(-> & ->)|(ls & rt & En & ->)].
+ exfalso.
pose proof(no_bloom_body f ps YyD sh D)as X;clear -X;vm_compute in X;discriminate X.
+ exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as <-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCB p))(Qcr.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:YcJa t raw safe ->YaFJ t raw safe.
Proof.
intros(A & B & C & R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start YB8 e ->reached QG.entry_call start YyD s ->
Yo e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->YbbN e bo raw data m cap ->
lreach YB8 e YyD s ->Qdx.YbV s YyD bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdOX start s YyD M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ R)as[(Bad & _)|(pc & ls & sh & val & z & (vs & Args & Look & _) & Call & _ & Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Me),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 256)val(proj1 Me)eq_refl Call)as(p & Hp & Room & Limit & -> & Mem & Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as <-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in * end.
assert(Sb:s=b).
{ destruct(Qd9.lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(w & _ & Right)]];[discriminate Bad| |].
- destruct(Qd9.lreach_first _ _ _ _ Left)as[(_ & E)|(q & u & E & _)];[exact E|inversion E].
- exfalso;pose proof(Qcr.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in *;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e |+(strlit "heap_ptr",ValWord(Yaa he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h & _ & X & _);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs & Vals & Look & _).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as <-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qdx.YbV ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yaa he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yaa he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YP7 entry(Yaa he(n2w 256))he Yc3 Yc2 YF).
{ unfold YP7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(YedC e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count & _ & Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h & _ & _ & Front & (_ & _ & Fits & Low & High & Top) & _).
change(w2n Yy)with 2952790016 in Top.
change(w2n YF)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YlS d s0 k ->YcrX(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjj YyD bloom_call_price.
Proof.
intros Two Exits;refine(YcjK d _ _ _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ YaIa(YaI _ _ Yf7 Exits)))).
intros input ctxt s0 k(D & (Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout) & (Meter & _) & Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(Ycfp input ctxt s0 k D Sites Entries)as Inputs.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH QG.entry_call start 0 U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _);destruct(Inside(N.le_0_l _))as((Seeds & _) & _).
destruct(YedP start s M As)as(b & last & e & Rb & Tail & Way & Rest).
assert(Ce:1+1<=clock e).
{ pose proof(Ya5H d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaH _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Ye3D input ctxt s0 k 1 b last e D U1 P1 Seeds(Yde3 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>YdEc start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo & raw & data & m & cap & he & Ae & He & Le & Bo & Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End QdX8.

Module QbVS.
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
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh Qac.
Import QYX QjW Qaat Qrw Qb4 Qaz.
Import Qfy QbhF QdT.
Import QaXJ QnZ QbqV QaD.
Definition journal_output_regions key log bo arr b n:=YJu key bo arr b n \/ (b=log /\n=YH).
Import Qlz Qan.
Definition Ycbd {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaW b ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall st,reached QG.entry_call start YaW st ->YaG 2717909712(globals st) /\ (Ycbd start \/ YaG 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ygas input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & Visit & Next & Layout & Gap & Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ydsd Yk9 YqL b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YL0 first hdr bo)by(change(YL0(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:YnG first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(YnG(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(YmH input ctxt s0 k first _ first D Root(reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=YE bs)in *.
assert(Initial:Ycw first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(YdAM input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaH _ _ _ _ Reach);lia])U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
pose proof(YfZ start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaG 2717909712(globals b)).
{ change(YaG 2717909712(globals(Yl b)));rewrite <-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(YfZ start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yl b))(strlit "bs")=Some(ValWord r))in R;rewrite <-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as <-;exact Small.
- right;change(YaG 2749148992(globals(Yl b)));rewrite <-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End QbVS.

Module QdX9.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import Qcd3 Qlk QJ.
Import QcnN Qa3 Qnf Qd9 Qbe Qcr.
Import QbVh Q0W QbBs.
Import Qdx Qb3 Qay QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YI loop+(YI loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:
mapped start ->Ycj root start body price ->
reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->
n<=710000 ->YbV s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x /\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n /\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(YnI YI withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site & Nw & j & Iw & Bound & Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yasq x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End QdX9.

Module Qco7.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaKs QcnO QbVh Qa3 Qnf Qd9 Qcr Qg6 QaGZ.
Import QdfU Qczm QceQ QcoL Qdx QM9 Qay.

Import QdX9.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->
Ycj wb s(Yh guestFn_create_ether)wd_credit_price ->
Ycj wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
w2n n<=710000 ->YbV s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter & EndWork & FreshWork).
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply Yze.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as <-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in * end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yze _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qco7.

Module Qdg8.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QcRq QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QceQ QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qco7.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Import QdfX Qczl QdfY QcnT QcoL Qco7.
Import QaTs Qb7 Qbmk Qba Qah Qc8 QbVS Qdm Qb2 QDf Qaud QaKs.
Local Example keeps:keeps_key(strlit "bs")Ydm YaW=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>Ycbd(set_clock k s0) ->
Ycj QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(Yb9 _ _ _(YaI _ _
(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))
(YaI _ _(YaI _ _(Yd5u Ydh Yf7)(Yd5p Ydh Yf7))
(YaI _ _(withdrawal_create_price Ydh Yf7)(withdrawal_merge_price Ydh Yf7))))).
intros input ctxt s0 k(((D & Un) & Facts & Meter & Runs & _) & (Counts & Accounts) & Price & Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.

destruct(YcdJ input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold Ygu in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites0))as(U0 & P0).
destruct(Counts sys Root)as(Out & Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Ycj wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(Yb3F(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once & Lex & Mark & Shape).
destruct(Ya2r _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb & caller & args & ls & rt & Rb & R0 & X & Enter & Eq).
pose proof(Yac _ _ _ _ R0)as Seen.
pose proof(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs & _ & _ & Low & High & _).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite <-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(YyQ(YhN 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget Limit r t j).
Qed.
End Facts.

Eval vm_compute in Qco7.withdrawal_cost.
End Qdg8.

Module QdYa.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qb6.
Import QJ.
Local Opaque evaluate Yi source_work.
Lemma Ylla {F} root(start:state 64 F)f args ps body ret tail:
FLOOKUP Yi f=Some(ps,(body,ret)) ->
~(exists en,reached root start body en) ->
Ycj root start(Seq(panLang.Call(Some(None,None))f args)tail)
(1+YI(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite Ybn in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite <-?Ybn in W.
destruct(YaQ YI c s)as[j J];rewrite J in W;injection W as <-.
change(1+j<=1+YI c).
unfold c in J,Site;rewrite Ybn in J;cbn[work_layer]in J;unfold Yi4 in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as <-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as <-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as <-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End QdYa.

Module Qb1c.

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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Import QbES Qb0J.
Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.
Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg.
Import QdgU Qce8 Qb0M.
Import Qce9 Qcfa.
Import Qbov QbRg.
Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 QdXF.
Import Qb7J Qcfe.
Import QcA4 QbVP.
Import QbVQ Qcff Qcfg Qdg4.
Import QbL3.
Import QdXR QcSf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzL QdXS QbMt Qb7H QdgP QcRY Qbvz Qb6F Qa7O QbFe Q5l Qb2 QbkB QiJ QmQ Qgl QhM QkJ Qxn.
Import Qdg6 QcSg Qh4.
Import Classical_Prop.
Import QBx.

Definition fixed:N:=1561000107300782718191.
Definition last p:=QcSj.allowance fixed(Y0L p).
Import QbVS Qdg8.

Definition smaller(p:prices)(f:mlstring):=if bool_decide(f=strlit "process_withdrawals")then Qco7.withdrawal_cost else Y0L p f.
Lemma YkgK(start:state 64 HostMemory.HostMemory)p:
Yafd QG.entry_call start(Y0L p) ->
Ycj QG.entry_call start(Yh guestFn_process_withdrawals)Qco7.withdrawal_cost ->
Yafd QG.entry_call start(smaller p).
Proof.
intros Calls W f ps body sh In D;unfold smaller;destruct(bool_decide _)eqn:B;[|exact(Calls _ _ _ _ In D)].
apply bool_decide_spec in B;subst f.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact W.
Qed.

Definition YiL7:=match YaW with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition remainder:=match YaW with Seq _ q=>q|_=>panLang.Skip end.
Lemma YiNn:YaW=Seq(panLang.Call(Some(None,None)) (strlit "process_unchecked_system_transaction")YiL7)remainder.
Proof. reflexivity. Qed.
Theorem YkaZ(p:prices)rate a b short_b d k large spent total:
(forall cost,region_quote QcA7.YbX9 silent(QcA5.known_env cost)QbVO.YO8=Some(open_value cost(fixed,QcSj.final_sites))) ->
62000000000000<=rate -> YGj rate Ysy a -> YGj rate YeU b ->
covered_starts(fun _ _ s0 k=> ~QbVS.Ycbd(set_clock k s0) ->Ych rate QG.entry_call(set_clock k s0)YeU short_b) -> YGj rate request_program d ->
Qb1b.pool(last p) (Y0L p)a short_b d 15%nat YaW=Some large ->
Qb1b.pool(last p) (smaller p)a b d 15%nat YaW=Some k ->
k+rate*234880305<=spent ->
large+rate*203641025<=spent ->
1000<=spent ->
region_quote(from_beacon spent)silent block_known Yjd=Some total ->
YdBM p total.
Proof.
intros Final Big S T T2 Req Full Price SmallCap Lower Gap Head.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _ Ydh(Qdg8.withdrawal_phase Ydh Yf7)))
(YaI _ _(QdX8.covered_bloom_call_late 17 ltac:(lia) (Qb6F.YcMI Ydh Yf7)) (YaI _ _(YaI _ _(QdX2.YicF 17 ltac:(lia) (Qb6F.YcMI Ydh Yf7))S) (YaI _ _(YaI _ _ T T2) (YaI _ _ Req(YaI _ _ Qb7E.sharp_set(YaI _ _ Qb7E.sharp_root Qb7I.state_root_low)))))))).
intros input ctxt s0 r((D & Facts & Wd) & CheapBloom & (Hash & System) & (Rows & Few) & Request & SetCost & RootCost & Z)Calls.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
assert(Bloom:Ycj QG.entry_call(set_clock r s0)YyD bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);vm_compute;discriminate. }
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock r s0)M B(YhK _(proj1 M)Sites))as(U & P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(YhIq(set_clock r s0)u M B U P At)as(H & Cap).
rename Rows into Loop.
pose proof(QcSj.YiKv fixed Final(set_clock r s0) (Y0L p)M Hash CheapBloom Calls SetCost RootCost Z rate Big)as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)Ysy sys))as[(sys & Reach)|Absent].
2:{ rewrite YiNn in At,E,W.
pose proof(QdYa.Ylla _ _ _ _ _ _ _ _ QaDZ.YcEB Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ Gap));vm_compute;discriminate. }
destruct(QbVS.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp & Ph & Low & High)&Size).
assert(Reduced:room u<=234880305).
{ rewrite(YD9 u hp Ph High);change(w2n Yy)with 2952790016;lia. }
destruct(classic(QbVS.Ycbd(set_clock r s0)))as[Small|NotSmall].
2:{ destruct Size as[Bad|(hh & Hh & Lh & Th)];[contradiction|].
assert(Red:room u<=203641025).
{ rewrite(YD9 u hh Hh Th);change(w2n Yy)with 2952790016;lia. }
pose proof(Qb1b.pool_ok(last p) (set_clock r s0) (Y0L p)rate a short_b d M Bloom Calls System Request(Few NotSmall)Done large Full u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ large) (N.mul_le_mono_l _ _ rate Red)))Lower). }
pose proof(Qb1b.pool_ok(last p) (set_clock r s0) (smaller p)rate a b d M Bloom(YkgK _ p Calls(Wd Small))System Request Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced)))SmallCap).
Qed.
End Qb1c.

Module QdYb.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qdd0 QcAE.
Theorem delta_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys(z:S),reached QG.entry_call start Yar sys ->reached Yar sys YbX z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yd1E sys z(YN _ _(proj1 M)_ _ Root)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3;pose proof(YaH _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(YfxW out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Limit & Floor & Dir & (owns & Tabs & Cover) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->outer_delta sys z).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys z Root At.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(YhN 1 sys) (YhN 1 z)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End QdYb.

Module QdYc.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Import QaGn QiJ QeS.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Qaca Q91.
Import QMQ.
Import Q5l QaF QaI Qae QbdZ QaS.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qeu QcAE Qbhe Qh4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yaj b tx 16 acc /\Yaj b acc 24 c /\w2n c<=2097152 /\
room b+160+128*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(YhN c sys)(YhN c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yo sys h ->w2n h<=w2n tx) ->YbT b tx ->
YZ b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(Yz6 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _ & Width).
change(Yaj b tx 16(Yv r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yv r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(YcaY b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Width Rr Cc)as End.
unfold room,YwO,Yo in *;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YaPs start lower ->
forall sys inc(b:S),reached QG.entry_call start Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & Name & _ & _ & Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys Ybk inc ->
reached Ybk inc YbG b ->Yl b=Yl inc ->accounts_taken sys b).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(YhN 1 sys)(YhN 1 inc)(YhN 1 b)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ Route) (You 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QdYc.

Module QcA8.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac Qgi Qgl QhM QJV Qam Qaf QbkD QbdZ Qbhe.
Import Qa2v QdYb QOT QiJ.
Import Qa0F QaOU Qbbw QbkJ QbQ9 Qbov.
Import Q5l QbRg QdYc.
Import QbVQ Qbyl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Local Opaque Ydw YbX source_work.
Import QcRp Qb7x.
Definition low_builder:N:=Eval vm_compute in counted_price 0 YcaX.
Definition low_both:N:=Eval vm_compute in Qbyl.low_scan_byte+(YI account_loop+scan_fee)/128+1.
Eval vm_compute in(low_builder,low_both,Qbyl.low_scan_byte).
Lemma low_counted m d:128*m<=d ->counted_price m(YcaX+Qbyl.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YI account_loop+scan_fee<=(low_both-Qbyl.low_scan_byte)*128)by(vm_compute;discriminate).
assert(V:Qbyl.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 YcaX);unfold counted_price.
revert U V;generalize(YI account_loop+scan_fee)low_both Qbyl.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite <-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite <-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis NormalTx:YddB.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys Yro z ->room sys<=room z+d) ->
(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych account_rate Yar sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(transaction_taken Ydh Yf7)
(YaI _ _(YbAg Ydh Yf7)(YaI _ _(transaction_delta Ydh Yf7) (YaI _ _ economical_rate NormalTx)))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yar sys Yro s)in At;change(Yga account_rate s Yro(low_builder+low_both*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Ybom sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).
change(room b)with(room(Yl b))in Took;rewrite <-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(Yaj(Yl b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(Yaj(Yl b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Yacf account_rate s Yro _ _(Qb7x.builder_counted s(YcaX+Qbyl.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(Yn _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low account_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG QOT.witness_rate account_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:account_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
forall d,(forall z,reached Yar sys Yro z ->room sys<=room z+d) ->
(forall z,reached Yar sys YbX z ->room sys<=room z+d) ->
Ych rate Yar sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Yb9 _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YPG account_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.






Check low_heap_at.
End QcA8.

Module Qdg9.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J.

Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.

Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg QbL3.
Import QceN Qce8 Qb0M QbcM.
Import QbVz.
Import Qce9 Qcfa.
Import Qbov QbRg.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start Yar sys ->Ych YrH Yar sys(Yh guestFn_run_frames)joint_frames_total) /\
Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _(joint_frames_hold A C)(QbcM.signer_delegation(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R & D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(YPG QbcM.YbT1 YrH y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 Qco4.
Import Qb7J Qcfe.
 
Definition way_price loops c l p:=exit_price(YKK loops c)c(Ydb l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YKK Ydb.
Theorem way_table_ok loops c names:Ykr root start c ->YaaG root start loops ->forall l m,Yfq C root start(Ydb l) ->
way_table loops c l names=Some m ->Yfq C root start(Ydb m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as <-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YLy C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as <- <- <-.
exact(Ycmv _ c(Ydb l)C root start(YNd root start loops c E L)E R p n W).
Qed.
End Table.

Definition sign_tx:list(mlstring*N):=((strlit "state_restore",Qbvw.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y50)::Ydmy).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QbcM.signer_flat)]).
Import QcQ QbVP Qco5.

Definition tail_tx:=(strlit "state_restore",Q4n.YRm)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yh7 tail_tx) []Yiv with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yh7 tail_tx) []Yiv=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Definition depth_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)pre_seed
[strlit "depth0_prepare";strlit "process_message"]with Some l=>l|None=>[]end.
Lemma depth_checked:way_table[] (Yh7 sign_tx)pre_seed[strlit "depth0_prepare";strlit "process_message"]=Some depth_rows.
Proof. vm_cast_no_check(eq_refl(Some depth_rows)). Qed.

Lemma tail_position:QbVR.stop_at 6%nat creation_body=Yiv.
Proof. reflexivity. Qed.
Definition creation_quote:=QbVR.prefix_quote 10%nat tail_fee(YKK[] (Yh7 sign_tx)) (Yh7 sign_tx) (Ydb depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import QcA4 QbVP.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Y6E p then true else Yacz p.
Definition live_fee(p:prog 64):=if warm_mark p then QaSb.YcFl+QvI.scan_cost(QvI.below(strlit "i")YadB)warm_body 16209571203249(address_limit+1)
else if Y6E p then QaSb.YcBR+QvI.scan_cost(QvI.below(strlit "i")Ya6z)YWU 16209571203248 slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(Yakd+0)+exit_fee).
Import QbVQ Qcff Qcfg QcA8.
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+Y8d.
Import QbIH Qb7K.
Definition small_quote:=QbIH.surcharge YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows).
Import QcSd QaRr QaKY Qaw.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=YdF false.
Definition first_quote:=row_price[] (Yh7 sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YOa first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YOa(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 98000000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QbIH.surcharge Yh7 YoU message_rows row_table way_table exit_price row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem both_local:Ybmu QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat ->
row_counts start ->YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
(forall sys,reached QG.entry_call start Yar sys ->Ych YrH Yar sys(Yh guestFn_run_frames)joint_frames_total) ->
Ych YrH QG.entry_call start Y7D del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YcNt(Frames x Rx) (Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed depth_rows Seed depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb pre_rows)400%nat YrH Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(vm_compute;reflexivity)Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ybmu Yar x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(QbIH.surcharge_ok YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YPG YrH credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QbL3.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(Qbvl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End Qdg9.

Module QcSk.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Import QbES Qb0J.
Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.
Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg.
Import QceN Qce8 Qb0M.
Import Qce9 Qcfa.
Import Qbov QbRg.
Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 Qco4.
Import Qb7J Qcfe.
Import QcA4 QbVP.
Import QbVQ Qcff Qcfg QcA8.
Import QbL3.
Import Qdg9 Qb7K QcSf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdC QcB QaKY Qgl.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.


Theorem warm_tx_paid(Scan:Qbyl.YddB):Yjj YDV YDg ->YJF ->YGj both_rate Yd1 both_iteration_flat.
Proof.
intros G Bl;
assert(D:Ydrn)by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).

refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Yh1 Ydh)YgnG) (YgK0 Ydh Yf7))(YaI _ _(YbEI G Bl)(YaI _ _ covered_row_counts(YaI _ _(YaI _ _ covered_receipt(YaI _ _ Qbvw.state_restore_covered Qco5.Yhg6))(YaI _ _(transaction_merge_work Ydh Yf7)(YaI _ _(low_heap_at Scan Ydh Yf7 YrH ltac:(vm_compute;discriminate))(YaI _ _(YaI _ _(Yfe0 Ydh Yf7)D)(YaI _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & (Receipt & Undo & Quick) & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(Yad _ _ _ Setup)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(YfVg credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(Yf8q _ M B U P) (fun x R=>YcNm _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M Counts Dels L Log)Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx(Destroy x Rx)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.


Print warm_tx_bound.
End QcSk.

Module QcA9.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
 
Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaG low(globals s).
Definition floor_ok(p:prog 64):bool:=YjK[]p && YhO p && excludes_site YlV Yl9 p.
Import Qh4.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem YhmJ root(start:state 64 F)g body(inv:state 64 F ->N ->Prop):
(forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
exists price,Yga C(dec_clock s)body price /\
match r with None|Some panSem.Continue=>exists m,m<n /\ inv u m /\ YI(While g body)+price+m<=n|_=>price<=n end) ->
forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->
Yga C s(While g body) (YI(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as -> _;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price & Pay & next).
destruct(YaQ YI body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X & Y);change(room(dec_clock s))with(room s)in X.
rewrite <-Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;cbn[owed resumes]in X;
try solve[injection W as <-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m & smaller & next & cost);
destruct(YaQ YI(While g body)u)as[h Hw];
destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YP _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2 & Y2);
rewrite Hw in W;injection W as <-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End QcA9.

Module Qco8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import Qc2.

Definition YgKQ(gas:word 64):=N.min 16777216(w2n gas).
Definition YkTJ(limit:N)(a b gas:word 64):=
w2n a+YgKQ gas<=limit /\ w2n b+w2n gas<=limit.
Definition charge(gas left bank sg floor:word 64):=
YVb false(gas-left-bank-sg)%w floor.
Definition allowance(limit:N)(a b:word 64):=2*limit-(w2n a+w2n b).

 
End Qco8.

Module Qb1d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import Qc2.

Definition Yh15(w:word 64):word 64:=if word_lt w(n2w 0)then n2w 0 else w.
End Qb1d.

Module QcBa.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import QcN QJ QaM.
Import Qc2 Qco8 Qb1d.
Definition counters {F} (s:state 64 F)bo a b:=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
Yj s bo 0=panSem.Word a /\Yj s bo 8=panSem.Word b.
Definition YkJN(gas left bank intrinsic regular sg:word 64):=
let launch:=w2n(YbNW gas intrinsic regular)in
let reserve:=w2n(Ycf9 gas intrinsic regular)in
w2n bank<=reserve+w2n intrinsic /\ w2n left+w2n bank<=w2n gas /\
exists spill(raw:word 64),w2n left+spill<=launch+w2n regular /\
(raw+bank)%w=n2w(reserve+(w2n intrinsic-w2n regular)+spill) /\ sg=Yh15 raw.
End QcBa.

Module Qb7L.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import QcN QJ QaM.
Import Qc2 Qco8 Qb1d.
Import Q49 Qam Qb0 QaH Qay QG QcBa Qaf QQ Qaa QU.
Local Opaque evaluate Yi.
Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F -> N -> Prop).
Definition YcHX(s:state 64 F):=reached QG.entry_call start YeU s.
Definition residual(s:state 64 F)left:=forall bo a b,counters s bo a b ->allowance limit a b<=left.
Definition charge_site s t entry pay:=YcHX s /\
reached QG.entry_call start Yd1(dec_clock s) /\
evaluate(Yd1,dec_clock s)=(None,t) /\
reached Yd1(dec_clock s)Yar entry /\reached Yar entry(Ydmu charge_tail)pay.


Definition charge_inputs:=forall s t entry pay settled out gas left bank sg floor,
charge_site s t entry pay ->reached Yar entry Ybfh settled ->
Ya settled(strlit "gas")gas ->Ya settled(strlit "out")out ->
Yj settled out 0=panSem.Word left ->Yj settled out 56=panSem.Word bank ->
Ya pay(strlit "used_before_refund") (gas-left-bank)%w ->
Ya pay(strlit "tx_state_gas_nat")sg ->
eval pay(RField 2(Var Local(strlit "intrinsic")))=Some(ValWord floor) ->
exists bo a b intrinsic regular,counters pay bo a b /\YkTJ limit a b gas /\
w2n intrinsic<=w2n gas /\w2n regular<=w2n intrinsic /\w2n regular<=16777216 /\
w2n floor<=YgKQ gas /\YkJN gas left bank intrinsic regular sg /\
debit(dec_clock s) (w2n(YbNW gas intrinsic regular)-w2n left).


End Rows.
End Qb7L.

Module Qdha.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import QcN QJ QaM.
Import Qc2 Qco8 Qb1d.
Import Q49 Qam Qb0 QaH Qay QG QcBa Qaf QQ Qaa QU.
Local Opaque evaluate Yi.
Import Qb7L Qb1d.




Section Rows.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F -> N -> Prop).




End Rows.
End Qdha.

Module QdYd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import QcN QJ QaM.
Import Qc2 Qco8 Qb1d.
Import Q49 Qam Qb0 QaH Qay QG QcBa Qaf QQ Qaa QU.
Local Opaque evaluate Yi.
Import Qb7L Qb1d.
Import Parameters.
Import Qdha QcL Qai Qaw.
Section LocalCharge.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F -> N -> Prop).



Definition body_tail:=forall entry z ret pay last v fin bo a b,
reached QG.entry_call start Yar entry ->
evaluate(Yar,entry)=(Some(panSem.Return ret),z) ->
reached Yar entry(Ydmu charge_tail)pay ->
evaluate(Ydmu charge_tail,pay)=(Some(panSem.Return ret),last) ->
reached(Ydmu charge_tail)pay charge_tail v ->
evaluate(charge_tail,v)=(Some(panSem.Return ret),fin) ->
counters v bo a b -> counters z bo a b.
Definition funded(s:state 64 F)fuel:=exists bo a b,counters s bo a b /\ w2n a<=limit /\ w2n b<=limit /\ allowance limit a b<=fuel.


End LocalCharge.
End QdYd.

Module QcBb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qat Qak QaF Qa7 Qfb QaX Q4S QbFl QaJ QY Qag Qcv.
Open Scope N_scope.

Import QcN QJ QaM.
Import Qc2 Qco8 Qb1d.
Import Q49 Qam Qb0 QaH Qay QG QcBa Qaf QQ Qaa QU.
Local Opaque evaluate Yi.
Import Qb7L Qb1d.
Import Parameters.
Import Qdha QcL Qai Qaw.
Import QdYd QZZ Qo4 QNF.
Import extra.
Lemma YgZl {F}(s t:state 64 F):
evaluate(Yd1,dec_clock s)=(None,t) -> 2<=clock s.
Proof.
intros E;destruct(N.eq_dec(clock(dec_clock s))0)as[Zero|Pos];[|change(clock s-1<>0)in Pos;lia].
unfold Yd1 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
rewrite Zero in E;discriminate E.
Qed.
Section History.
Context {F:Type} (start:state 64 F) (limit:N) (debit:state 64 F -> N -> Prop).




End History.
End QcBb.

Module Qdhb.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRr QcSe.
Import QGl QbMt.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yd1 st ->evaluate(Yd1,st)=(None,u) ->
sourceBase<=Y1d st /\Y1d st+row_bytes<=Y1d u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ybtj start st 0 M B U P(N.le_0_l _)At)as(h & fp & sp & Ptr & Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low & High & _);change(Yo st h)in Ph.
destruct(YaQ YI Yd1 st)as(k & W).
destruct(YbEt st u k(proj1 Ms)Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & _ & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & _ & To & _).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Yau9 decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1 & (H1 & _) & _ & Grow1 & _).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YcNm start entry 0 M B U P(N.le_0_l _)En)as(h2 & fp2 & sp2 & Ptr2 & Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3 & H3 & Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ybsu _ _ Ph),(Ybsu _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(Y1d s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=Y1d s ->Y1d s+row_bytes<=Y1d u<=w2n Yy ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite <-(N.div_add(2952790016-Y1d u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qdhb.

Module QdYe.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.

Import Qb2 QaB.
Import Qcfh QaS QaRr.
Import QbMt Qdhb.
Import QcA9 QcBb Qb7L.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop,
(forall s,YcHX start s ->I s 400000000) /\
(forall s t fuel,YcHX start s -> I s fuel ->
reached QG.entry_call start Yd1(dec_clock s) ->
evaluate(Yd1,dec_clock s)=(None,t) ->
2<=clock t ->exists used,used<=16777216 /\ used<=fuel /\ debit(dec_clock s)used /\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8279+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 flat ->
(forall s u,reached QG.entry_call start Yd1 s ->mapped s ->has_heap s ->
u<=16777216 ->debit s u ->Yga C s Yd1(fixed+rate*u)) ->
live_debits start debit ->Ych C QG.entry_call start YeU(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I & Init & Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YhmJ C QG.entry_call start tx_guard Yd1
(fun st j=>(clock st<2 /\ j=flat) \/ exists left,I st left /\ j=credit st left))
with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X & Heap);
[|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_ & ->)|(? & _ & ->)];unfold credit;lia].
exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- pose proof(YgZl _ _ Step)as T.
destruct Inv as[(Bad & _)|(left & Inv & ->)];[lia|].
change(YI(While tx_guard Yd1))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+ exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+ destruct(Advance _ _ _ Visit Inv Row Step Live)as(a & Limit & Paid & Debit & Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YI(While tx_guard Yd1))with 4 in X.
destruct(YglU input ctxt s0 k s D Ms U P At)as(hp & Ph & Low & High).
assert(Bound:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(Ybsu s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in *;nia|exact Heap].
Qed.
End QdYe.

Module QcSl.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.

Import Qb2 QaB.
Import Qcfh QaS QaRr.
Import QbMt.
Import QcA9 QcBb Qb7L.
Import QdYe Qgi Qgl QhM Qau QdC QcB.
Definition normal_rows C b :=covered_starts(fun _ _ s0 k=>
forall s t,reached QG.entry_call(set_clock k s0)Yd1 s ->
evaluate(Yd1,s)=(None,t) ->mapped s ->has_heap s ->Yga C s Yd1 b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0)Yd1 flat) ->
normal_rows C fixed ->
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0)YeU(4+calm_price flat fixed)).
Proof.
intros A B;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ A B)))).
intros input ctxt s0 k(D & Facts & Flat & Small).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Qau.Yad _ _ _ D)as Base.
destruct(YhG(set_clock k s0)M Base(YhK _(proj1 M)Sites))as(U & P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(Yd1,s)=(None,t))
D M Base U P Flat _ _).
- intros s u Site Ms H _(t & Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QcSl.
