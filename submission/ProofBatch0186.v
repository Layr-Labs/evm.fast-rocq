From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0052 ProofBatch0014 ProofBatch0004 ProofBatch0002 ProofBatch0059 ProofBatch0023 ProofBatch0024 ProofBatch0003 ProofBatch0039 ProofBatch0038 ProofBatch0020 ProofBatch0046 ProofBatch0013 ProofBatch0079 ProofBatch0047 ProofBatch0041 ProofBatch0036 ProofBatch0035 ProofBatch0029 ProofBatch0018 ProofBatch0106 ProofBatch0075 ProofBatch0022 ProofBatch0012 ProofBatch0025 ProofBatch0034 ProofBatch0001 ProofBatch0045 ProofBatch0053 ProofBatch0069 ProofBatch0074 ProofBatch0054 ProofBatch0006 ProofBatch0011 ProofBatch0068 ProofBatch0070 ProofBatch0040 ProofBatch0021 ProofBatch0026 ProofBatch0044 ProofBatch0145 ProofBatch0055 ProofBatch0065 ProofBatch0085 ProofBatch0093 ProofBatch0128 ProofBatch0130 ProofBatch0078 ProofBatch0076 ProofBatch0051 ProofBatch0060 ProofBatch0134 ProofBatch0061 ProofBatch0139 ProofBatch0067 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0125 ProofBatch0135 ProofBatch0062 ProofBatch0140 ProofBatch0037 ProofBatch0073 ProofBatch0080 ProofBatch0120 ProofBatch0057 ProofBatch0089 ProofBatch0151 ProofBatch0113 ProofBatch0154 ProofBatch0058 ProofBatch0072 ProofBatch0105 ProofBatch0087 ProofBatch0043 ProofBatch0019 ProofBatch0146 ProofBatch0119 ProofBatch0008 ProofBatch0010 ProofBatch0005 ProofBatch0017 ProofBatch0042 ProofBatch0032 ProofBatch0155 ProofBatch0159 ProofBatch0156 ProofBatch0161 ProofBatch0184 ProofBatch0167 ProofBatch0185 ProofBatch0142 ProofBatch0077 ProofBatch0095 ProofBatch0126 ProofBatch0132 ProofBatch0133 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0063 ProofBatch0129 ProofBatch0169 ProofBatch0174 ProofBatch0175 ProofBatch0176 ProofBatch0082 ProofBatch0056 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0141 ProofBatch0123 ProofBatch0118 ProofBatch0097 ProofBatch0116 ProofBatch0131 ProofBatch0091 ProofBatch0071 ProofBatch0009 ProofBatch0049 ProofBatch0090 ProofBatch0099 ProofBatch0028 ProofBatch0084 ProofBatch0064 ProofBatch0083 ProofBatch0066 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0122 ProofBatch0124 ProofBatch0121 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0117 ProofBatch0127 ProofBatch0111 ProofBatch0050 ProofBatch0158 ProofBatch0162 ProofBatch0163 ProofBatch0172 ProofBatch0147 ProofBatch0148 ProofBatch0149 ProofBatch0152 ProofBatch0160 ProofBatch0170 ProofBatch0164 ProofBatch0144 ProofBatch0143 ProofBatch0179 ProofBatch0171 ProofBatch0183 ProofBatch0165 ProofBatch0157 ProofBatch0109 ProofBatch0136 ProofBatch0094 ProofBatch0178 ProofBatch0150 ProofBatch0108 ProofBatch0015 ProofBatch0153 ProofBatch0173 ProofBatch0168 ProofBatch0182.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From InitE.InitE Require SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel Parameters.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE Require Parameters.
Module QesI.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf.
Import Qerh Qerj Qerk.
Import Qerl Qerm Qeru.
Import QTO Qes2 Qes1 Qes0 Qes3.
Theorem Ympj:covered_starts(fun _ _ s0 k=>YmpC(set_clock k s0)2 ->YmpF(set_clock k s0)2 ->Ymoo(set_clock k s0)2).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmpB(Yab _ _ Ye5(Yab _ _ Ycn Yei)))).
intros input ctxt s0 k(Full&D&Facts&Meter&Runs&_)WD Req.
set(start:=set_clock k s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(Ycd QG.entry_call start 1 U1 P1)as(U2&P2).
exact(YmpG input ctxt s0 k 2 D U2 P2(Yvd input ctxt s0 k 1 D U1 P1 Seeds)Txs Full WD Req).
Qed.
Theorem Ympk:covered_starts(fun _ _ s0 k=>YmpC(set_clock(k+5)s0)2 ->YmpF(set_clock(k+5)s0)2 ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmpI(Yi9 5 _ Ympj))).
intros input ctxt s0 k(Use&Limits)WD Req;exact(Use(Limits WD Req)).
Qed.
End QesI.
Module QesJ.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf.
Import Qerh Qerj Qerk.
Import Qerl Qerm Qeru.
Import QTO Qes2 Qes1 Qes0 Qes3.
Import Qes9 QesH QesG QesI.
Theorem Ympl:covered_starts(fun _ _ s0 k=>YmpF(set_clock k s0)2).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmpB(Yab _ _ Ye5(Yab _ _ Ycn Yei)))).
intros input ctxt s0 k(Full&D&Facts&Meter&Runs&_).
set(start:=set_clock k s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(Ycd QG.entry_call start 1 U1 P1)as(U2&P2).
exact(Ympg input ctxt s0 k 2 D(Yvd input ctxt s0 k 1 D U1 P1 Seeds) (Ympi input ctxt s0 k 2 D U2 P2(YmpR input ctxt s0 k 0 D U1 P1 Seeds Txs))).
Qed.
Theorem Ympm:covered_starts(fun _ _ s0 k=>YmpC(set_clock(k+5)s0)2 ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ympk(Yi9 5 _ Ympl))).
intros input ctxt s0 k(Use&Req)WD;exact(Use WD Req).
Qed.
End QesJ.
Module QesK.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf.
Import Qerh Qerj Qerk.
Import Qerl Qerm Qeru.
Import Qes2 Qes1 Qes0 Qes3.
Import Qes8 QesJ.
Theorem Ympn:covered_starts(fun _ _ s0 k=>YmpC(set_clock k s0)2).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
set(start:=set_clock k s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call start 1 U1 P1)as(U2&P2).
exact(YmpP input ctxt s0 k 2 D U2 P2).
Qed.
Theorem Ympo:covered_starts(fun _ _ s0 k=>forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ympm(Yi9 5 _ Ympn))).
intros input ctxt s0 k(Use&WD);exact(Use WD).
Qed.
End QesK.
Module QesL.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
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
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Import SiteTracker QdjP.
Import QdjQ QdkE.
Theorem account_index_system input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Y8b start sys out en packet bs pl rows n bo arr ->indexed_rows lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(row_index input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly ltac:(now rewrite G)Hi Rx).
Qed.
End QesL.
Module QesM.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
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
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 Qc1 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qc1 Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Import SiteTracker QdjP.
Import QdjQ QdkE Qdva Qdw2 Qdve Qdw0 Qdw3.
Theorem Ympp input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Y8b start sys out en packet bs pl rows n bo arr ->YlkV start en 2 ->1=lower ->slab_rows lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)Beacon EqLow hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib))by(now rewrite G).
destruct(Yljg input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor D Root(reached_trans _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before ltac:(lia) (proj1 Ord)L)as(Range0&Selected0&Words0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(Yljf(N.max(w2n nib+64)(w2n YG))bs)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend Range0 Selected0 Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable Words0 U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((_&_&RowKeep) &_).
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ Gq Nzq Ckq))as RowIt.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit RowIt)(SiteTracker.Y8 _ _ _ _ Ly))as RowPath.
subst lower.
refine(YlkZ q input ctxt s0 fuel en b y bs D U P(reached_trans _ _ _ _ _ _ Root Sys)Build Frame RowPath _ _ Beacon).
- pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&NameBs&_).
assert(EqGlobals:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame). rewrite<-EqGlobals;exact NameBs.
- intros a SpRow NiRow EndRow;apply RowKeep;left;split;[apply N.max_lub;[exact(NiRow nib Nib)|exact SpRow]|exact EndRow].
Qed.
End QesM.
Module QesN.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q6x Q7Z QUM QCD QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Quc Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdTm Qdgm QdgZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNZ QeN SiteTracker QrC.
Import QdjP QdjQ QdvJ QdvK QdvL QdkE QesL Qdw5.
  Import Qdw3 QesM Qdw4 Qdw0 Qepg.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(0+1).
Hypothesis P:YB QG.entry_call start(0+1).
Hypothesis Seeds:YbI start(0+1).
Hypothesis Txs:Yfe start(0+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Hypothesis Words:forall inc,reached QG.entry_call start Yec inc ->2<=clock inc ->YlkV start inc 2.
Theorem Ympq sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YhQ s ->Ylkc(0+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:0+1+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(sys_builder_origin sys0 s(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k 0 inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(Ympp input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(0+1)D Base U P Root To ToEn Build Frame Visit Entry Facts(Words inc(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))eq_refl hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Ympr:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YhQ s ->Ylkc 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(YmlK 2)Ye5)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k((Spare&D) &Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(Ylkd 2 s(Ympq input ctxt s0(k+2)D U1 P1 Seeds Txs(system_merge_words input ctxt s0(k+2)D Meter Runs U1 P1 Spare)(Ycw 2 sys)(Ycw 2 s) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At))).
Qed.
End Facts.
End QesN.
Module QesO.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Quc Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdTm Qdgm QdgZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNZ QeN SiteTracker QrC.
Import QdjP QdjQ QdvJ QdvK QdvL QdkE QesL Qdw5.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Ymps sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YhQ s ->indexed_builder(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(sys_builder_origin sys0 s(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(account_index_system input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Ympt:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YhQ s ->indexed_builder 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(indexed_builder_clock 2 s(Ymps input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 s) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At))).
Qed.
End Facts.
End QesO.
Module QesP.
Import QJ9 QtP QB0 Qzj QZ Qau.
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
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QGf QcF Qat QZ QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qgc Qd3J QdIq QdIu Q7I.
Import Qeop Qeoo Qeoj Qdyv QdgT.
Definition compact_at {F}(mid:state 64 F)tx sources lower:=forall a outtab m D,charged mid a ->Yl mid tx 32=Word outtab ->Yl mid outtab 24=Word m ->YmkJ F sources a(w2n m)D ->D<>0 ->forall q inner,List.In q YtO ->reached Ybf mid q inner ->lower<=clock inner ->compact_entry(YmkI a(w2n m)D)inner.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yl mid tx 32=Yl b tx 32/\YnD b mid tx/\Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ (forall p k,Yc9 sources p k ->w2n packet+96<=w2n p) /\ compact_at mid tx sources lower/\ forall inner,reached Ybf mid YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&SnapOuter&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact(proj1(proj2(proj2 SnapOuter)))|];split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|split;[intros p k J;exact(proj1(SrcSpan p k J))|]]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
split.
2:{
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap]. }
unshelve epose proof(QdgW.site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros a tab m D1 Charge Slot Count Peak Short q y Iq Ay Cy.
destruct(Loop q y Iq Ay Cy)as(((X1&T1&W1&RowsI&_& (Hist&_) &_) &_) &_).
exact(YmkP mid y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns sources h0 X1 a tab m D1 T1 W1 RowsI Hist(proj1 Directory)Charge Slot Count Peak Short).
Qed.
End QesP.
Module QesQ.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QZ.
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
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QdB QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qr3 QuN Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 QZ.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qr3 QuN Qcv QbU Qae QdB QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz Qr3 QuN Qgc QeN QdIv Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QXS Q7I Qeoc QesP.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,(forall h,Yn sys h ->w2n h<=w2n tx) /\w2n tx+72<=w2n(Yo outer) /\Yb7 b tx/\(forall p k,Yc9 sources p k ->w2n tx+96<=w2n p) /\FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnD b z tx/\Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\ (forall p k,Yc9 sources p k ->owns p k)) /\ compact_at z tx sources lower/\ forall inner,reached Ybf z YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(QesP.site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Outer0&Fields0&Dir0&Rt&High0&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Limit|split;[apply(Fields(Build_record_table 32 20 24 8));[unfold Qa0.tx_rows;cbn[List.In];tauto|change(Yl b tx 32=panSem.Word(Yo outer));rewrite<-Outer0;exact(proj2(proj1(proj2 Dir0)))]|split;[exact Fields|split;[intros p k J;pose proof(High0 p k J);lia|]]]];split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End QesQ.
Module QesR.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI QLd QO9 Qb1E Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QvW QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QnI QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG QLe Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh QTY Q5m Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX Qdf QhI QgP Qb8 QgT Qgg QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qd5 QaQ Qcb QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QcC QJ9 QVt QcF QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 QcD Qb9 Qev Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG Qaz QAW QfA QbU Q69 Qag Qah QQ QZ QaT QDm QeF QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c Q5j QTO QcvZ Qhv Qcqh Qq2 QSa QdK QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QZ QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf QciK QcD Qev Qas QT QU Qcb QdK Qaw Qa3 Qah QaI QQ QbF QaH Qai QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Qaz Q5j Qt5 QSa QfA QcI4 QbU QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS Qb8X.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Definition Ympu(start sys inc:S):Prop:=exists b first,reached QG.entry_call start YaM b/\reached YaM b body first/\ Y09 Yk2 b Yof first sys/\reached QG.entry_call start body sys/\ reached body sys Yec inc.
Definition Ympv(start sys inc:S):Prop:=exists b,reached QG.entry_call start YaM b/\Yvc Yk2 b sys/\reached YaM b body sys/\ reached QG.entry_call start body sys/\reached body sys Yec inc.
Theorem Ympw input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys Yec inc ->lower<=clock inc ->Ympv start sys inc \/Ympu start sys inc.
Proof.
intros D start U P Rs Seen Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(YjaP sys inc _(proj1 Ms)Late)as(target&Target).
destruct(YU1 input ctxt s0 k sys lower target D Rs Target ltac:(lia)U P)as(b&Rb&Path&_).
pose proof Path as Path2;rewrite(proj1 beacon_call_shape)in Path2.
destruct(Yfza Yk2 Yof b sys(path_mapped _ _ _ _ M Rb)Path2)as(first&Rf&_&Entry&Cases).
assert(Rf2:reached YaM b body first)by(rewrite(proj1 beacon_call_shape);exact Rf);clear Rf Path2.
destruct Cases as[->|After];[left;exists b|right;exists b,first];repeat split;assumption.
Qed.
Lemma later_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->lower+1+1<=clock inc ->Ympu start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out/\reached Yaq out body sys/\ reached body sys Yec inc/\Y8b start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Time(b&first&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaP sys inc _(proj1 Ms)Late).
destruct(YjaO input ctxt s0 k(lower+1)D U2 P2(Yvd input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaM b body sys).
{ destruct Target as(target&Target);destruct(YU1 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:Yzl sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(YkPW input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(o&inc2&packet&Root&To&Seen2&Name2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Root(conj To(conj Seen Scan))).
Qed.
Lemma beacon_merge_facts input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->lower+1+1<=clock inc ->Ympv start sys inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out/\reached Yaq out body sys/\ reached body sys Yec inc/\Y8b start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Time(b&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhnq input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcb.Yx6 b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdM start sys bs arr).
{ change(YdM start(Yj sys)bs arr);rewrite Fr.
exact(YiqZ input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YedW input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
pose proof(Yaf _ _(proj1 Qdf.block_pointer_after_init)YaM b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6p input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:Yzl sys).
{ apply(Yhqb input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yay(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Yba b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yo q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YsL sys bs).
{ destruct(Ycxw input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(YsL(Yj sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yezn input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yj sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yj sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(YkPX input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(o&inc2&packet&Ro&To&Seen2&_&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists o,packet,bs,pl,rows,n,bo,arr;exact(conj Ro(conj To(conj Seen Scan))).
Qed.
  Theorem Ympx input ctxt s0 k lower sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->reached QG.entry_call start body sys ->reached body sys Yec inc ->lower+1+1<=clock inc ->exists out packet bs pl rows n bo arr,reached QG.entry_call start Yaq out/\reached Yaq out body sys/\ reached body sys Yec inc/\Y8b start sys out inc packet bs pl rows n bo arr.
Proof.
intros D start U P Seeds Txs Rs Seen Time.
destruct(Ympw input ctxt s0 k(lower+1)sys inc D U P Rs Seen ltac:(lia))as[First|Later].
- exact(beacon_merge_facts input ctxt s0 k lower sys inc D U P Seeds Time First).
- exact(later_merge_facts input ctxt s0 k lower sys inc D U P Seeds Txs Time Later).
Qed.
End QesR.
Module QesS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qem QbL Qcl Qcn Qfl QrC Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai Qa9 QaQ Qcv Qab QbU QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ QQ QbU Qai Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL Qcv QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QrC QPV.
Open Scope N_scope.
Import Qdyx Qdyy Qeod Qeoe QesQ QesP Qeok Qeoo Qdyz QeoX QesR.
  Lemma pair_clock {F}(c:N)(sys z:state 64 F):pair_at c(Ycw c sys)(Ycw c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_pair_at(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->lower+1+1<=clock z ->pair_at(lower+1+1)sys z.
Proof.
intros Root0 inc b fh z1 Route Build Frame Visit Entry Loop Tail At Time.
pose proof(Yaa _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(Ympx input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route ltac:(lia))as(out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QesQ.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&_&High&_&_&Dir& (owns&Tabs&Cover) &_&All).
refine(YlnQ start sys z1 bs tx msg fence first owns h0 outer sources(lower+1+1)M(reached_trans _ _ _ _ _ _ Root0 At)Limit Floor Tabs Cover High Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
Theorem system_taken_at sys inc(b:S):reached QG.entry_call start sys_body sys ->reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_taken sys b.
Proof.
intros Root0 Route Build Frame Time.
destruct(Ympx input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route Time)as(out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&_&_&_&_&_&_&_&_&Builder).
destruct(Builder b Build Frame)as(_&Fields&initialX&_&_&_&_&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
End At.
Theorem system_pair_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_taken sys b) /\ (forall inc b fh z,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->pair_at 0 sys z)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(taken_clock 2 sys b(system_taken_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 inc)(Ycw 2 b) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail At.
refine(pair_clock 2 sys z(system_pair_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys) (Yg3 2 _ _ _ _ Root)(Ycw 2 inc)(Ycw 2 b)(Ycw 2 fh)(Ycw 2 z) (Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(Yg3 2 _ _ _ _ Visit)Entry _(Yg3 2 _ _ _ _ Tail)(Yg3 2 _ _ _ _ At) (N.le_add_l _ _))).
exact(YHf 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End QesS.
Module QesT.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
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
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Import SiteTracker QepF.
Import QepG QepH.
Theorem account_index_system input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Y8b start sys out en packet bs pl rows n bo arr ->indexed_rows lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(row_index input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly ltac:(now rewrite G)Hi Rx).
Qed.
End QesT.
Module QesU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qav Qbd Qak QbU Qcv Qfk Qki QeN QNZ QaW Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJD QdPw QdQ9.
  Definition start_mark(p:prog 64):bool:=match p with Dec key _ _(Dec key2 _ _ _)=>bool_decide(key=strlit "idx") &&bool_decide(key2=strlit "aw")|_=>false end.
Example start_scope:forallb(YaD start_mark YqY)(functions guestAst)=true/\ excludes_site start_mark YqY YbX=true/\ True.
Proof. split;[|split;[|exact Logic.I]];vm_compute;reflexivity. Qed.
Example start_merge_cut:forallb(cut_entry merge_mark start_mark YqY)(functions guestAst)=true/\ YfA merge_mark start_mark YqY Yae=true/\ YfA merge_mark start_mark YqY YhQ=false/\ Ye1 merge_mark Yae=[YaY;YaY;YaY;YaY].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example start_incorporation_split:exists q,Yh guestFn_incorporate_tx_into_block=Seq Ybb q/\excludes_site start_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_marked:start_mark YhQ=true.
Proof. reflexivity. Qed.
Example start_site_marks:merge_mark YaY=true/\start_mark YaY=false/\start_mark Ybb=false.
Proof. repeat split;reflexivity. Qed.
Lemma none_code_start {F}(p:prog 64)(s t:state 64 F):code s=Yi ->evaluate(p,s)=(None,t) ->code t=Yi.
Proof. intros C E;exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq p Skip)s) (seq_right_run _ _ _ _ E))). Qed.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_start_cut:forallb(cut_entry Y4B start_mark YqY)(functions guestAst)=true/\ YfA Y4B start_mark YqY sys_body=true/\ YfA Y4B start_mark YqY YhQ=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_start_rest:exists q,Yec=Seq YaY q/\excludes_site start_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example start_rest_scope:excludes_site start_mark YqY YKn=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YhQ YKn excludes_site.
Lemma no_start {F}(s u:state 64 F)p:code s=Yi ->excludes_site start_mark YqY p=true ->reached p s YhQ u ->False.
Proof. intros C E R;pose proof(YaR _ _(proj1 start_scope)p s _ u C E R)as Bad;rewrite start_marked in Bad;discriminate Bad. Qed.
Lemma start_self {F}(z st:state 64 F):code z=Yi ->reached YhQ z YhQ st ->st=z.
Proof.
intros C R;pose proof R as R0;rewrite builder_entry_shape in R0 at 1;destruct(Y7n _ _ _ _ _ _ _ R0)as[(_&E)|(v&V&_&R1)];[exact E|].
exfalso;exact(no_start(set_var(strlit "idx")v z)st YKn C start_rest_scope R1).
Qed.
Theorem builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached Yae sys YhQ st ->exists inc b,reached Yae sys YaY inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b YhQ st/\Yj st=Yj b.
Proof.
intros C R;destruct start_merge_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=YaY)as ->by(destruct In1 as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t st q(none_code_start _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YhQ in In4,Enter2.
pose proof(start_self c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
Theorem sys_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YhQ st ->exists inc b,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b YhQ st/\Yj st=Yj b.
Proof.
intros C R;destruct sys_start_cut as(Closed&Root&Bad&Only);destruct start_site_marks as(_&N1&N2).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct sys_start_rest as(q0&Shape0&X0).
rewrite Shape0 in Path;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[Path1|(t0&Et0&Later0)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t0 st q0(none_code_start _ _ _ Ci Et0)X0 Later0). }
clear Path;rename Path1 into Path.
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite start_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct start_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof start_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_start t st q(none_code_start _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite start_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
rewrite E2 in In4,Enter2;change(Yh guestFn_update_builder_from_tx)with YhQ in In4,Enter2.
pose proof(start_self c st Cb In4)as ->.
exists inc,b;split;[exact Seen|split;[exact Build|split;[reflexivity|split;[exact Enter2|reflexivity]]]].
Qed.
End QesU.
Module QesV.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QNZ QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QNZ QeN Qb6r QvS.
Import SiteTracker QGf QepF QepG QesU QrC.
  Lemma more_lchild {F} c p(s:state 64 F)q u:lchild p s q u ->lchild p(Ycw c s)q(Ycw c u).
Proof.
intro H;destruct H.
- apply(l_dec x sh e p(Ycw c s)val);[unfold Ycw;rewrite eval_set_clock;assumption|assumption].
- apply l_seql.
- apply l_seqr;apply YHf;[assumption|discriminate].
- apply l_branch;unfold Ycw;rewrite eval_set_clock;assumption.
- pose proof(l_wbody g p(Ycw c s)w)as G;rewrite YN2 in G by assumption;apply G;[unfold Ycw;rewrite eval_set_clock;assumption|assumption|unfold Ycw;cbn;lia].
- pose proof(l_wnext g p(Ycw c s)w r(Ycw c u))as G;rewrite YN2 in G by assumption;apply G; [unfold Ycw;rewrite eval_set_clock;assumption|assumption|unfold Ycw;cbn;lia|apply YHf;[assumption|match goal with H:_ \/_|-_=>destruct H as[-> | ->];discriminate end]|assumption].
- pose proof H as(? &_&_&T);pose proof(l_handler dst tag key h f args(Ycw c s)body ls rt exn(Ycw c u)sh(more_entry c _ _ _ _ _ _ H))as G;rewrite YN2 in G by exact T.
apply G;[apply(YHf c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption|unfold Ycw;rewrite is_valid_value_set_clock;assumption].
- pose proof H as(? &_&_&T);pose proof(l_cont key sh f args q(Ycw c s)body ls rt val(Ycw c u)(more_entry c _ _ _ _ _ _ H))as G;rewrite YN2 in G by exact T.
apply G;[apply(YHf c body(set_locals ls(dec_clock s)));[assumption|discriminate]|assumption|assumption].
Qed.
Lemma more_lreach {F} c root(start:state 64 F)p s:lreach root start p s ->lreach root(Ycw c start)p(Ycw c s).
Proof. induction 1;[apply lr0|eapply lrs;[eassumption|apply more_lchild;assumption]]. Qed.
Lemma more_rows {F} c g p(s x:state 64 F):rows_from g p s x ->rows_from g p(Ycw c s)(Ycw c x).
Proof.
induction 1 as[|x y r w Rx IH G Nz Ck E O];[apply rows_none|].
refine(rows_next g p _(Ycw c x)_ r w IH _ Nz _ _ O);[unfold Ycw;rewrite eval_set_clock;exact G|unfold Ycw;cbn;lia|].
rewrite YN2 by exact Ck;apply YHf;[exact E|destruct O as[-> | ->];discriminate].
Qed.
Lemma row_facts_clock {F} c(y:state 64 F):account_row_facts(Ycw c y) ->account_row_facts y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&reserve&T&Wk&Sp&Rg).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X,reserve.
split;[exact(YIY reserve(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(Yvh(Ycw c y)y bs tx buf arr msg owns X eq_refl Wk)|split;[exact(YmU(Ycw c y)y msg eq_refl Sp)|exact Rg]]].
Qed.
Definition builder_rows {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->rows_known lower u.
Lemma builder_rows_clock {F} c(s:state 64 F):builder_rows c(Ycw c s) ->builder_rows 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(row_facts_clock c).
refine(H(Ycw c u)(Yg3 c _ _ _ _ R)E(Ycw c hd)(more_rows c _ _ _ _ Rows)w r(Ycw c v)_ Nz _ _ Cont _ q _ _).
- unfold Ycw;rewrite eval_set_clock;exact G.
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;apply YHf;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;exact(more_lreach c _ _ _ _ L).
Qed.
Theorem rows_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(s:S),reached QG.entry_call start Yae sys ->reached Yae sys YhQ s ->builder_rows(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(account_directory out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_rows:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YhQ s ->builder_rows 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(builder_rows_clock 1 z(rows_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At))).
Qed.
End Facts.
End QesV.
Module QesW.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QNZ QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QNZ QeN.
Import SiteTracker QepF QesU QrC.
Import QesV QepG QepH QepI.
  Lemma indexed_facts_clock {F} c(y:state 64 F):indexed_row_facts(Ycw c y) ->indexed_row_facts y.
Proof. intros(A&B);exact(conj(row_facts_clock c y A)(index_site_clock c y B)). Qed.
Definition indexed_builder {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->indexed_rows lower u.
Lemma indexed_builder_clock {F} c(s:state 64 F):indexed_builder c(Ycw c s) ->indexed_builder 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(indexed_facts_clock c).
refine(H(Ycw c u)(Yg3 c _ _ _ _ R)E(Ycw c hd)(more_rows c _ _ _ _ Rows)w r(Ycw c v)_ Nz _ _ Cont _ q _ _).
- unfold Ycw;rewrite eval_set_clock;exact G.
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;apply YHf;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;exact(more_lreach c _ _ _ _ L).
Qed.
Theorem index_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(s:S),reached QG.entry_call start Yae sys ->reached Yae sys YhQ s ->indexed_builder(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(account_index_directory out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_index_rows:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YhQ s ->indexed_builder 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(indexed_builder_clock 1 z(index_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At))).
Qed.
End Facts.
End QesW.
Module QesX.
Import QaQ Qap Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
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
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR QpH QPv QBj QGa QQj QBs QN QG QAW Qcv QbU QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Import SiteTracker QdjP.
Import QdjQ QdkE QdwK Qdwf.
Theorem Ympy input ctxt s0 fuel(sys out en b first_head:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Y8b start sys out en packet bs pl rows n bo arr ->keyed_rows lower first_head.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord Low PL BO BOend(fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
exact(Ylls input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly ltac:(now rewrite G)Before Hi Rx).
Qed.
End QesX.
Module QesY.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Quc Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdTm Qdgm QdgZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNZ QeN SiteTracker QrC.
Import QdjP QdjQ QdvJ QdvK QdvL QdkE QesT QesW QdwK Qdwf QesX QepK.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Ympz sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YhQ s ->Ymkn(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(sys_builder_origin sys0 s(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(Ympy input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Ymq0:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YhQ s ->Ymkn 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(Ymko 2 s(Ympz input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 s) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At))).
Qed.
End Facts.
End QesY.
Module QesZ.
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
Import QT Qao QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QNZ Qcg QdPt QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Qak Qaf QdPx Qcz.
Import IRPreSettled Qdgi.
Import QCZ QeoX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdvJ QeoY QdvW QeoZ Qdw5.
  Local Opaque YbX Ybf source_work.
Import Qeoy.
  Import QepL QeqJ QesK Qdw4 QesN Qeos QesO.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Section Price.
Local Abbreviation fee:=QdwM.row_fee.
Variable C:N.
Hypothesis Rate:300000000000<=C.
Lemma Row:covered_starts(fun _ _ s0 k=>row_budget C fee QG.entry_call(set_clock k s0)).
Proof.
refine(Ya8 _ _ _ Qdwg.Yllu).
intros input ctxt s0 k Row0 x;refine(Row0 C x _).
refine(N.le_trans _ 300000000000 _ _ Rate);vm_compute;discriminate.
Qed.
Definition low_builder:N:=low_price fee 0 storage_fixed.
Definition low_both:N:=storage_rate+(YA account_loop+fee)/128+1.
Lemma Ymq1 m d:128*m<=d ->low_price fee m(storage_fixed+storage_rate*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YA account_loop+fee<=(low_both-storage_rate)*128)by(unfold low_both;pose proof(N.div_mod(YA account_loop+fee)128 ltac:(discriminate));pose proof(N.mod_lt(YA account_loop+fee)128 ltac:(discriminate));lia).
assert(V:storage_rate<=low_both)by(unfold low_both;pose proof(N.div_mod(YA account_loop+fee)128 ltac:(discriminate));pose proof(N.mod_lt(YA account_loop+fee)128 ltac:(discriminate));lia).
change low_builder with(low_price fee 0 storage_fixed);unfold low_price.
revert U V;generalize(YA account_loop+fee)low_both storage_rate;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys YhQ z ->room sys<=room z+d) -> (forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt C Yae sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Row Ycn)(Yab _ _(transaction_taken Ycn Yei) (Yab _ _(Yab _ _(QeqJ.transaction_storage_at C Rate)Ympo)(Yab _ _(transaction_index_rows Ycn Yei) (Yab _ _(Ylkf Ycn Yei) (QepK.Ymkq Ycn Yei))))))).
intros input ctxt s0 k((Cost&Facts) &Accounts& (Storage&Limits) &Rows&Slabs&Keys)sys Root d Acc Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR C s YhQ(low_builder+low_both*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&_&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YWJ C s YhQ _ _(QepL.low_counted fee C s(storage_fixed+storage_rate*d)tx acc m(fun x X=>Cost x(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At X))) (Slabs sys s Root At)(Keys sys s Root At)Ms Hs(Rows sys s Root At)Ts Slot Cell _)(Ymq1(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z.
exact(Storage sys z Root Z Mz Hz(Limits Yae sys z(or_introl eq_refl)Root Z)d(Bound z Z)).
Qed.
Theorem system_builder_share:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YhQ z ->room sys<=room z+d) ->(forall z,reached sys_body sys Ybf z ->room sys<=room z+d) ->Ybt C sys_body sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Row Ycn)(Yab _ _ Qeos.joint_system_tables(Yab _ _ QesS.system_pair_tables(Yab _ _(Yab _ _(QeqJ.storage_at C Rate)Ympo) (Yab _ _(QesO.Ympt Ycn Yei) (Yab _ _(Ympr Ycn Yei) (QesY.Ymq0 Ycn Yei)))))))).
intros input ctxt s0 k((Cost&Facts) &Tables&Pairs& (Storage&Limits) &Known&Slabs&Keys)sys Root d Acc Bound s At Ms Hs.
change(reached sys_body sys YhQ s)in At;change(YdR C s YhQ(low_builder+low_both*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(proj2(Tables sys Root))as Outer;destruct(Pairs sys Root)as(Accounts&Pair).
destruct(Qeoe.system_builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs&Enter).
destruct(Accounts inc b Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YWJ C s _ _ _(QepL.low_counted fee C s(storage_fixed+storage_rate*d)tx acc m(fun x X=>Cost x(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At X))) (Slabs sys s Root At)(Keys sys s Root At)Ms Hs(Known sys s Root At)Ts Slot Cell _)(Ymq1(w2n m)d ltac:(lia))).
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
pose proof(reached_trans _ _ _ _ _ _ Root Az)as Rs.
destruct(Qeoe.Ymk6 b s z(proj1 Ms)Fs Enter Rz)as(fh&Visit&Entry&Loop&Tail).
assert(Cb:Qdyv.charged b 0).
{ destruct(proj1(Tables sys Root)inc b Seen Build Fb)as(_&tx2&acc2&c2&T2&S2&C2&_&Ch);destruct Ch as(tx3&acc3&c3&T3&S3&C3&_).
exists tx3,acc3,c3;split;[exact T3|split;[exact S3|split;[exact C3|apply N.le_0_l]]]. }
pose proof(Pair inc b fh z Seen Build Fb Visit Entry Loop Tail Az)as Two.
pose proof(Outer inc b fh z 0 Seen Build Fb Visit Entry Loop Tail Az Cb)as Lists.
exact(Storage sys_body sys z(or_intror eq_refl)Root Az Mz Hz Two(Limits sys_body sys z(or_intror eq_refl)Root Az)d(Bound z Az)).
Qed.
End Price.
Eval vm_compute in low_builder.
End QesZ.
Module Qesa.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qcg Qvu.
Section Bind.
Context {F:Type} (C:N).
Lemma Ymq2 root(start:state 64 F)key sh f args q a b d: (forall s body ls rt v z,reached root start(DecCall key sh f args q)s ->mapped s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbZ root start body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->Ybt C root start q b ->Ybt C root start(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YdS _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:YbZ root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))as Rb.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz Y o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End Qesa.
Module Qesb.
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
Import QN QT QQ QaQ QJ QG Qcq QaT Qlc QbY Qcc Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdJa Qdqn QiZ Qdqo Qdqp Qcz Qcg.
Definition Ymq3 {F} root(start:state 64 F):=forall p s,hot p=true ->reached root start p s ->YZ s.
Lemma Ymq4 {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ymq3 QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1&A2&A3&A4).
refine(Yld hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma Ymq5 {F} root(start:state 64 F)k sh n stride half q:Ymq3 root start ->hot(DecCall k sh(strlit "htab_new")(YI6 n half)q)=true ->YboD n stride half=true ->forall s body ls rt v z,reached root start(DecCall k sh(strlit "htab_new")(YI6 n half)q)s ->mapped s ->QJ.entry_call s(strlit "htab_new")(YI6 n half)body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+Yaw stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms(vs&A&L&_)New.
destruct(Sites _ _ Target R)as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[YI6 extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkVC in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkVB en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
rewrite(Ytr z h1(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Ytr s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qesb.
Module Qesc.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 Qcs3 QPI QuY QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QN QaM QqO QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QkV QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QTi QTO QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Q6K Q1J QKn Qc3y QkV QUh QyK Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc Qcq QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QdDl Qd9S QdDm QTO QdOp QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg QdPO Qfl QdPV QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx Qesa Qesb Qdqo Qcq.
Definition Y0L(args:list(exp 64)) (n h:N):bool:=match args with|panLang.Const x::panLang.Const y::nil=>N.eqb(w2n x)n&&N.eqb(w2n y) (2*h) |_=>false end.
Lemma Ymq6 args n h:Y0L args n h=true ->args=YI6 n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[Y0L];rewrite Bool.andb_true_iff,!N.eqb_eq;intros[A B].
unfold YI6;rewrite<-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition Ymq7 k sh f args(q:prog 64):option N:=if hot(DecCall k sh f args q)then if Y0L args 20 32 then Some 4248 else if Y0L args 52 8 then Some 1720 else None else None.
Lemma Ymq8 {F} C root(start:state 64 F)k sh f args q a b d:Ymq3 root start ->Ymq7 k sh f args q=Some d -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbZ root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->Ybt C root start q b ->Ybt C root start(DecCall k sh f args q) (YA(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply Ymq2;unfold Ymq7 in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new")by(unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(Y0L _ _ _)eqn:A in G.
- injection G as<-;apply Ymq6 in A;subst args.
exact(Ymq5 _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(Y0L _ _ _)eqn:D in G;[|discriminate].
injection G as<-;apply Ymq6 in D;subst args.
exact(Ymq5 _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End Qesc.
Module Qesd.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdPO Qfl QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx Qesc Qesb.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a) (if has_loop pivot a then plain b else surcharge b)) |Dec _ _ _ b=>plus(Some(YA p))(surcharge b) |DecCall key sh f args b=>match Ymq7 key sh f args b with|Some d=>plus(Some(YA p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b))) |None=>plus(Some(YA p))(plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YA p+flat)else None|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:Ymq3 root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->Ybt C root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Hypothesis body_ok:Ybt C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ybt C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->).
eapply Y1S;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply Y1S;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[Ymq7 ?key ?sh ?f ?args ?tail]=>destruct(Ymq7 key sh f args tail)as[d|]eqn:Size end.
{ apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y1S;[refine(Ymq8 C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qesd.
Module Qese.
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
Import QN QT QQ QaN QaQ QJ Qbj QaT Qlc QbY Qar QaF1 QiF Qay Qao Qab.
Open Scope N_scope.
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QJ QeQ Qao Qar QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qcg QdJa.
Local Opaque evaluate Yi.
Lemma fresh_room {F}(s mid:state 64 F):mapped s ->YZ s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->room mid+row_bytes<=room s.
Proof.
intros M(h&fp&sp&Ptr&O)New.
destruct(Ydh s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVK in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVL en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVA fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
rewrite(Ytr mid h1(proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(Ytr s h(proj1 Ptr)ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.
Lemma Ymq9 {F} C root(start:state 64 F)p q a b flat:Ybt C root start p a ->Ybt 0 root start p flat ->Ybt C root start q b ->forall s,reached root start(Seq p q)s ->mapped s ->has_heap s -> (forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->YdR C s(Seq p q) (1+N.max a(flat+b-C*row_bytes)).
Proof.
intros P Flat Q s Re M H Grow r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
pose proof(proj1(Flat s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H None u j L ltac:(discriminate)J))as Cost.
pose proof(N.mul_le_mono_l _ _ C(Grow u eq_refl))as Space;rewrite N.mul_add_distr_l in Space.
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+N.max a(flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End Qese.
Module Qesf.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\ forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:Yky(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in*;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in*;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.
Local Transparent Yi guestAst.
Lemma fixed_item_decl:Yky(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:Yky(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:Yky(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:Yky(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:Yky(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
  Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w/\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in*;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0|- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\ forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YST(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YhxN|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(m:=w2n n)in*;clearbody m;rename H into M8 end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in*;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End Qesf.
Module Qesg.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QdJL QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Transparent Yi guestAst.
Lemma slices_decl:Yky(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:Yky(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:Yky(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:Yky(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E/\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y3t _ _ In)as Top;unfold YgD,slots_most in*;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? &E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v|- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Ye4 slices_cost);(strlit "alloc",Ye4 84);(strlit "memcpy",guarded fits copy_price YkQF); (strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True)); (strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(Yt8 F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QA0.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkQI|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>apply(Ye2(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w|- inside ?x _=>exact(next_slice x i In A B)end] |split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Yb1 F YA(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in*;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,hashes_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in*;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in*;lia).
next_element In i;unfold after,hash_step in*;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Yb1 F YA(Yh guestFn_decode_access_list)records_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in*;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,records_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in*;lia).
all:try(apply Hr;unfold after,records_price,record_step in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j&In' & -> &Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in*;lia).
1:{ next_element In' j;unfold after,hash_step in*;lia. }
next_element In i;unfold after,record_step,hash_step in*;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Yb1 F YA(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(Ypa F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in*;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,grants_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in*;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in*;lia).
all:next_element In i;unfold after,grant_step in*;lia.
Qed.
End Qesg.
Module Qesh.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qesg QJ Qcg.
  Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Yb1 F YA records_round record_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in*;lia).
next_element In' j;unfold after,hash_step in*;lia.
Qed.
Theorem grant_work F:@Yb1 F YA grants_round grant_step.
Proof.
refine(Ypa F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in*;lia).
Qed.
  End Qesh.
Module Qesi.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qesg.
  Local Opaque item_cost.
Theorem wide_work F:@Yb1 F YA(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YST]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Yb1 F YA(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(Ypa F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Ye2(up_with l(strlit "j") (strlit "v")len8 60 4000))end; [exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G]; [apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End Qesi.
Module Qesj.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import QjB QVa ProtectedGlobal.
Import Q7j QWx Qa7 Qo0.
Import Qa0Z Qar Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcg QdW8 QdZA Qdat QdfP QdfQ Qa7a QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition YmqA:N:=Eval vm_compute in YlNj YDE.
Definition YmqB:N:=Eval vm_compute in 200+YlNg YDE.
Definition YFo:N:=Eval vm_compute in(YA(While YS3 YBB)+YmqA)/32+1.
Definition YmqC:N:=Eval vm_compute in YlNz YBB 24 YmqA.
Definition YmqD:N:=Eval vm_compute in YlNz auth_row 120 YmqB.
Lemma YmqE a b:a<=b ->YlNj a<=YlNj b.
Proof. intro H;pose proof(count_mono a b H);pose proof(YlNi a b H);unfold YlNj;lia. Qed.
Lemma YmqF a b:a<=b ->YlNg a<=YlNg b.
Proof. intro H;pose proof(count_mono a b H);unfold YlNg;lia. Qed.
Section Lists.
Context {F:Type}.
Theorem YmqG hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YDE ->has_heap s ->YKK YFo YAk s(Yh guestFn_decode_access_list)YmqC.
Proof.
change(Yh guestFn_decode_access_list)with(YlNx YBB 24).
refine(list_paid YBB 24 32 YmqA record_step YFo _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(YlNk u t hp0 fp0 sp0 i arr cnt lo hi k M P O I L D Lt ltac:(lia)E W0)_).
exact(YmqE _ _ Small).
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
destruct(YbC9 u t hp0 fp0 sp0 M P O E)as(next&Pn&On&Grow).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;refine(YbC3 u t hp0 fp0 sp0 recs i a M P O R I _ ltac:(lia)E).
intros off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(w2n_lt hp0);pose proof(YbCB recs i off ltac:(lia)Sm)as B;rewrite<-Eq in B;lia.
- exact(record_work F).
- intros u r z M H E Res;exact(Yl8f F u r z M H E Res).
Qed.
Theorem YmqH hp fp sp p len(s:state 64 F):mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n hp ->w2n len<=YDE ->has_heap s ->YKK YFo YAk s(Yh guestFn_decode_authorizations)YmqD.
Proof.
change(Yh guestFn_decode_authorizations)with(YlNx auth_row 120).
refine(list_paid auth_row 120 96 YmqB grant_step YFo _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp fp sp p len s).
all:lazymatch goal with|- _=_=>vm_compute;reflexivity| |- _<=_=>vm_compute;discriminate| |- _=>idtac end.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t k(M&P&O&R&I&L&D&B0&B1&B2)Lt Small E W0.
refine(N.le_trans _ _ _(YlNh u t hp0 fp0 sp0 i arr cnt lo hi _ _ _ k M P O I L D Lt ltac:(lia)E W0)_).
pose proof(YmqF _ _ Small)as Le.
assert(Eq:YmqB=200+YlNg YDE)by(vm_compute;reflexivity);rewrite Eq.
lazymatch goal with|-100+?x+_<=_=>assert(x<=20)by(vm_compute;discriminate)end;lia.
- intros hp0 fp0 sp0 arr cnt recs i lo hi u t(M&P&O&R&I&L&D&B0&B1&B2)Lt E.
assert(Fit:w2n recs+120*w2n cnt<=dimword 64)by(pose proof(w2n_lt hp0);lia).
destruct(YbD1 u t recs i(w2n cnt)arr M R I Lt Fit ltac:(lia)E hp0 fp0 sp0 P O ltac:(lia))as(next&Pn&On&Grow&_).
exists next;split;[exact Pn|split;[exact On|split;[exact Grow|]]].
intros a Low;destruct(YbD1 u t recs i(w2n cnt)a M R I Lt Fit Low E hp0 fp0 sp0 P O ltac:(lia))as(_&_&_&_&Same);exact Same.
- exact(grant_work F).
- intros u r z M H E Res;exact(Yl8g F u r z M H E Res).
Qed.
End Lists.
End Qesj.
Module Qesk.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z Qao Qay QbM QeQ QaP Qbn Qds Qg3 QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcz Qcg QdW8 QdZA Qdat QdfQ QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz QdZ4 QdZ6 QdZA Qdar QdJv QdW7 Qdat Qds.
  Section Credit.
Context {F:Type}.
Local Abbreviation paid C:=(YKK C 0).
  Lemma bind_credit C dear key sh f args q b(s:state 64 F): (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->@Yb1 F YA body dear) ->floor_ok(DecCall key sh f args panLang.Skip)=true -> (forall vs body ls rt v z j,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YA body(set_locals ls(dec_clock s))=Some j ->mapped z ->has_heap z ->exists rest,paid C(set_var key v(set_locals(locals s)z))q rest/\j+rest+C*room z<=b+C*room s) ->dear<=b ->mapped s ->has_heap s ->paid C s(DecCall key sh f args q) (YA(DecCall key sh f args q)+b).
Proof.
intros P Ok Q Cap M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(YdS _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:@Yb1 F YA body dear).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r1]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Body(set_locals ls(dec_clock s))_ _ _ M Bd Good J)as X.
assert(Mz:mapped z)by exact(YI _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection W as<-;injection E as<- <-;injection D0 as<- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U&_);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as<- <-;destruct(Fl eq_refl)as(U&Y);change(room z<=room s)in U.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q vs body ls rt v z j ltac:(first[exact Args|reflexivity])ltac:(first[exact L|reflexivity])ltac:(first[exact Bd|reflexivity])J Mz Y)as(rest&Qr&Cr);destruct(Qr o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
  Definition YmqI:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,kx k) /\ forall a n w' k,w2n n<=YgD ->kr(panSem.RStruct[ValWord a;ValWord n])w' k|_=>False end.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition YmqJ(count:word 64)(l:env)(_:world)(a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\w2n count<=YgD.
Theorem YmqK:@spec_ok F(strlit "rlp_list_to_slices")YmqI.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)(Qdag.YlFW)eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;try solve[apply Hx].
all:match goal with Sz:w2n ?n<=YiW _ _ _|-goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(YmqJ n))end.
{ eexists _,_,_,_,_;split;[reflexivity|exact Bn]. }
intros l u c(o&i&arr&q&le& -> &Ln);reduce;look;tests;try solve[apply Hx].
all:try solve[apply Hr;assumption].
all:eexists _,_,_,_,_;split;[reflexivity|exact Ln].
Qed.
  Lemma YmqL(c z:state 64 F)vs v:mapped c ->has_heap c ->locals c=FEMPTY|++list.ZIP([strlit "p";strlit "len"],vs) ->List.map(shape_of(a:=64))vs=[One;One] ->evaluate(Yh guestFn_rlp_list_to_slices,c)=(Some(panSem.Return v),z) ->exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=YgD/\room z+16*w2n n<=room c.
Proof.
intros M H L Sh E;destruct vs as[|[[p]|?|? ?][|[[len]|?|? ?][|? ?]]];try discriminate Sh.
pose proof(YB4 _ c)as W;lazymatch type of W with YND _ ?w=>set(w0:=w)in W end.
destruct(Yaz YA(Yh guestFn_rlp_list_to_slices)c)as[k K].
destruct(YmqK _ _ _ Qdag.YlFW c _[ValWord p;ValWord len] (fun _=>True)(fun v _ _=>exists a n,v=panSem.RStruct[ValWord a;ValWord n] /\w2n n<=YgD)M W L eq_refl(conj(fun _=>Logic.I)(fun a n w' k Hn=>ex_intro _ a(ex_intro _ n(conj eq_refl Hn))))_ _ _ E ltac:(discriminate)K)as(w1&W1&a&n& -> &Few).
destruct(Yl8X F _ _ _ Qdag.YlFW c _[ValWord p;ValWord len] (fun _=>True) (fun v w' _=>forall a n:word 64,v=panSem.RStruct[ValWord a;ValWord n] ->space w'+w2n(n*n2w 16)%w<=space w0)M W L eq_refl(conj(fun _=>Logic.I)(conj(proj1(YkYw c _ W)H)(fun v w' k _ _ Q=>Q)))_ _ _ E ltac:(discriminate)K)as(w2&W2&Q).
exists a,n;split;[reflexivity|split;[exact Few|]].
pose proof(Q a n eq_refl)as Q1;rewrite<-(YkYv z _ W2),<-(YkYv c _ W)in Q1.
assert(Size:w2n(n*n2w 16)%w=16*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 16:word 64))with 16;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite Size in Q1;exact Q1.
Qed.
End Credit.
Check @YmqL.
End Qesk.
Module Qesl.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qesg QJ Qcg.
  Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Definition repeat_cost:N:=item_cost+2*slices_cost+field_cost+10000+hash_step*slots_most.
Lemma YmqM {F} (s t:state 64 F)j:mapped s ->evaluate(records_round,s)=(None,t) ->source_work YA records_round s=Some j ->j<=repeat_cost.
Proof.
revert s t j.
assert(Price:forall vs w,List.length vs=List.length(List.map strlit["i";"recs";"lst"]) ->goes list_specs 60 records_round(ZIP(List.map strlit["i";"recs";"lst"],vs))w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=repeat_cost) (fun _ _ _=>True)).
{ intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun _:N=>True).
assert(Hx:forall k,kx k)by(intros;exact I).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try apply Hx.
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
apply kept_turn;[apply Hx|reduce;split;intro G].
all:mwalk;try apply Hx;try solve[unfold after,repeat_cost,hash_step in*;lia].
next_element In' j;unfold after,hash_step in*;lia.
}
intros s t j M Run J.
destruct(Yhso F s(List.map strlit["i";"recs";"lst"]))as(vs&L&En).
pose proof(@goes_sound F list_specs 60(list_specs_ok F)records_round s _ _ 0 _ _ _ _ M En(@YB4 F s) (Price vs _ L)None t j Run ltac:(discriminate)J)as Out.
rewrite N.add_0_l in Out;destruct Out as(l&w&_&_&Q);exact Q.
Qed.
End Qesl.
Module Qesm.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import QjB QVa Qdo ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QcGF Qao Qay QbM QeQ QaP Qbn Qds QdXz Qdm8 QdY4 QdmA Qesf Qesg Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcz Qcg QdW8 QdmB Qesh QdfQ QdfR QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf QdJv QdW7 Qesh Qds Qesk.
  Import Qesl.
Definition entry_rate:N:=Eval vm_compute in(YA(While YS3 YBB)+repeat_cost)/72+1.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YKK entry_rate 0).
Local Abbreviation loop:=(While YS3 YBB).
Definition loop_steps:N:=YA loop.
Lemma entry_fits:loop_steps+repeat_cost<=entry_rate*72.
Proof. vm_compute;discriminate. Qed.
Lemma below_count(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YS3=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YS3,YBf in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Local Opaque entry_rate record_step repeat_cost.
Section Body.
Variable guard:exp 64.
Variable body:prog 64.
Hypothesis Below:forall(s:state 64 F)i arr cnt v,Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Hypothesis Work:@Yb1 F YA body record_step.
Hypothesis Again:forall(s t:state 64 F)j,mapped s ->evaluate(body,s)=(None,t) ->source_work YA body s=Some j ->j<=repeat_cost.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+32<=room s.
Hypothesis Fl:floor_ok body=true.
Hypothesis Ex:ordinary_or_raise body=true.
Hypothesis St:nested_stride(strlit "i")body=Some 1.
Hypothesis Fr:QaN.framed(strlit "lst")body=true.
Hypothesis Fits:YA(While guard body)+repeat_cost<=entry_rate*72.
Theorem body_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s(While guard body) (2*YA(While guard body)+record_step+entry_rate*(40*m)).
Proof.
induction m as[|m IH]using N.peano_ind;intros s i M H I L Left r t k E good W;unfold spare.
all:assert(Zero:forall r0:option(panSem.result 64),spare 0 r0=0)by(intros[[]|];reflexivity).
all:change(match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>0 end)with(spare 0 r);rewrite Zero.
all:rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
all:pose proof(evaluate_eqn(While guard body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
all:destruct(eval s guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
all:destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
all:assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
all:pose proof(Below s i arr cnt v I L G Nz)as Lt.
{ lia. }
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(Yaz YA body(dec_clock s))as[j J].
pose proof(Work(dec_clock s)_ _ _ M B nt J)as Pay.
pose proof(YdS body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaO,J in W.
pose proof(Ys8 body Ex _ _ _ B)as Exit.
destruct res as[res|].
- destruct res;cbn[Qf0.YaBY]in Exit;try contradiction;cbn[Ykh]in W;injection W as<-;injection E0 as -> ->;(split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low1&_);apply(N.mul_le_mono_l _ _ entry_rate)in Low1);lia|first[discriminate|intros _;exact(proj2(Low eq_refl))]]).
- cbn[Ykh]in W;destruct(Yaz YA(While guard body)u)as[h Hw].
pose proof(Again(dec_clock s)u j M B J)as Repeated.
pose proof(Shrinks(dec_clock s)None u M H B(or_introl eq_refl))as Smaller;change(room(dec_clock s))with(room s)in Smaller.
assert(Iu:Ya u(strlit "i")(i+n2w 1)%w).
{ pose proof(YhI(strlit "i")body 1 St(dec_clock s)i I)as Next;rewrite B in Next;exact Next. }
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt])).
{ rewrite(QaN.Ybg _ body Fr _ _ _ B Logic.I);exact L. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 cnt);lia).
destruct(IH u _(YI _ _ _ _ B M)(proj2(Low eq_refl))Iu Lu ltac:(rewrite Ei;lia)_ _ _(eq_sym E0)good Hw)as(X&Y).
rewrite Zero in X;rewrite Hw in W;injection W as<-;split;[|exact Y].
assert(entry_rate*(room u+32)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Smaller).
replace(40*N.succ m)with(40*m+40)by lia;rewrite N.mul_add_distr_l in*;lia.
Qed.
End Body.
Theorem loop_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s loop(2*loop_steps+record_step+entry_rate*(40*m)).
Proof.
refine(body_credit YS3 YBB below_count(record_work F) (@YmqM F) (Yl8f F)_ _ _ _ entry_fits arr cnt m).
all:vm_compute;reflexivity.
Qed.
Lemma return_paid(s:state 64 F):mapped s ->has_heap s ->paid s YG7(YA YG7).
Proof.
intros M H;apply YlNo;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YG7 in*;rewrite YaO in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Definition loop_flat:N:=20+(1+((2*loop_steps+record_step)+YA YG7)).
Definition tables_flat:N:=20+(84+loop_flat).
Definition list_flat:N:=100+(slices_cost+tables_flat).
Local Opaque slices_cost.
Theorem records_credit(s:state 64 F):mapped s ->has_heap s ->paid s(Yh guestFn_decode_access_list)list_flat.
Proof.
intros M H;change(Yh guestFn_decode_access_list)with(YlNx YBB 24);unfold YlNx,YlNw.
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate slices_cost(strlit "lst")_ _ _ _(slices_cost+tables_flat)s _ _ _(N.le_add_r _ _)M H)_); [| | |unfold list_flat;assert(YA(YlNx YBB 24)<=100)as Q by(vm_compute;discriminate);unfold YlNx,YlNw in Q;lia].
- intros ps b rt D;rewrite slices_lookup in D;injection D as<- <- <-;exact(slices_price F).
- vm_compute;reflexivity.
- intros vs b ls rt sl mid j A L Call J Mm Hm;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call,J end.
pose proof(slices_price F c0 _ _ _ M Call ltac:(discriminate)J)as Pj.
assert(Sh:List.map(shape_of(a:=64))vs=[One;One]).
{ cbn[extra.OPT_MMAP]in A;destruct(eval s _)as[v1|]in A;[|discriminate A];destruct(eval s _)as[v2|]in A;[|discriminate A];injection A as<-;apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape;inversion Shape as[|? ? ? ? S1 R1];inversion R1 as[|? ? ? ? S2 R2];cbn in S1,S2;cbn[List.map];rewrite<-S1,<-S2;reflexivity. }
destruct(YmqL c0 mid vs sl M H eq_refl Sh Call)as(a&n& -> &Few&Sm);change(room c0)with(room s)in Sm.
exists(tables_flat+entry_rate*(16*w2n n));split;[|assert(entry_rate*(room mid+16*w2n n)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Sm);rewrite N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YBf=Some(ValWord n))by(unfold bound,YBf;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n*n2w 24)%w=24*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 24:word 64))with 24;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate 84(strlit "recs")_ _ _ _(84+loop_flat+entry_rate*(16*w2n n))bound _ _ _ ltac:(lia)Mm Hm)_); [| | |unfold tables_flat;assert(YA(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w 24)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7)))<=20)by(vm_compute;discriminate);lia].
+exact YlO1.
+vm_compute;reflexivity.
+intros vs2 b ls2 rt rv z j2 A2 L2 Alloc J2 Mz Hz;cbn[extra.OPT_MMAP eval]in A2;rewrite Cnt in A2;injection A2 as<-.
rewrite C in L2;unfold lookup_code in L2;rewrite YkZ0 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(c1:=st)in Alloc,J2 end.
pose proof(YlO1 _ _ _ YkZ0 c1 _ _ _ Mm Alloc ltac:(discriminate)J2)as Pj2.
assert(N1:Ya c1(strlit "n")(n*n2w 24)%w)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(alloc_takes c1 z _ rv Mm Hm N1 Alloc)as(Tk&_);change(room c1)with(room mid)in Tk;rewrite Size in Tk.
exists(loop_flat+entry_rate*(40*w2n n));split;[|assert(entry_rate*(room z+24*w2n n)<=entry_rate*room mid)by(apply N.mul_le_mono_l;exact Tk);change(room bound)with(room mid);replace(40*w2n n)with(24*w2n n+16*w2n n)by lia;rewrite !N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(st1:=st)in*end.
refine(YV3 _ _ _ _ _ _(YlNs entry_rate 0 _ _ _ _(1+((2*loop_steps+record_step+entry_rate*(40*w2n n))+YA YG7))st1 _ Mz Hz)_); [|unfold loop_flat;assert(YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7))<=20)by(vm_compute;discriminate);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(entry:=st)in*end.
refine(seq_here entry_rate 0 loop YG7 _ _ entry _ _ Mz Hz).
*refine(loop_credit a n(w2n n)entry(n2w 0)Mz Hz _ _ ltac:(lia)).
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*intros u _ Mu Hu;exact(return_paid u Mu Hu).
Qed.
Theorem records_ready root(start:state 64 F):Ybt entry_rate root start(Yh guestFn_decode_access_list)list_flat.
Proof.
intros s _ M H r t k E Nt W;destruct(records_credit s M H r t k E Nt W)as(X&Y);split;[|exact Y].
destruct r as[[]|];cbn[spare]in X;lia.
Qed.
End Records.
Definition list_flat_value:=Eval vm_compute in list_flat.
Print entry_rate. Print list_flat_value.
End Qesm.
Module Qesn.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ QhC.
Import Parameters SourceSemantics.
Import QVa ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Qa0Z QyP Qar.
Import QcGH.
  Definition YmqN {F}(s:state 64 F)arr(cnt:word 64):Prop:=exists p hp fp sp lo hi,Ya s(strlit "recs")p/\YaH s hp fp sp/\YbD hp fp sp/\ Yrp s arr(w2n cnt)lo hi/\hi<=w2n hp/\ w2n p+w2n cnt*24<=w2n hp/\w2n arr+w2n cnt*16<=w2n p.
Lemma YmqO {F}(s u:state 64 F)arr cnt i:mapped s ->Ya s(strlit "i")i ->w2n i<w2n cnt ->YmqN s arr cnt ->evaluate(YBB,dec_clock s)=(None,u) ->YmqN u arr cnt.
Proof.
intros M I Ic(p&hp&fp&sp&lo&hi&P&Ptr&O&Desc&Hi&Region&Below)H.
pose proof(w2n_lt hp)as Fit.
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(YbC9(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ H Logic.I);exact P).
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbCB p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:Yrp u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbC3(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
exists p,next,fp,sp,lo,hi;refine(conj Pu(conj At(conj Ord(conj Du(conj _(conj _ Below))))));lia.
Qed.
End Qesn.
Module Qeso.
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
Import QbT QaP QeQ Qay QbM QT QN QQ Qds Qg3 Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import QdmA Qad QcJj QdmB.
Lemma YmqP(p len:word 64):YiW(w2n p)0(w2n len)<=w2n len.
Proof.
unfold YiW,YkNp,YgD,YNL,wrap in*.
lia.
Qed.
Section Slice.
Variable F:Type.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Definition slices_cost(size:N):N:=1000+count_steps size+400*15728640.
Definition slicing(size:N) (count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps size+400*w2n i.
Theorem slices_price(s:state 64 F) (a b:word 64):mapped s ->env_is s[(strlit "p",ValWord a);(strlit "len",ValWord b)] ->QbT.Ybq s(Yh guestFn_rlp_list_to_slices) (slices_cost(w2n b)).
Proof.
intros M Env;refine(goes_work F list_table 60 _ s _ _(list_table_ok F)M Env _).
intros w _;clear M Env;pose proof(YmqP a b)as BoundSpan.
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try solve[unfold count_steps,count_base,count_rate in*;lia].
all:unfold Yhxk in*;try match goal with H:match ?x with _=>_ end|- _=>destruct x as[[p0]|?|? ?];try contradiction end.
all:match goal with Sz:w2n ?n<=YiW _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=YgD)by(eapply N.le_trans;[exact Sz|apply YkNq;[apply Yi8|apply N.lt_le_incl,Yi8]]);apply(Ye2(slicing(w2n b)n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[right;split;[reflexivity|assumption]|];split;[lia|unfold count_steps,count_base,count_rate in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Fit&Li&Lc);assert(I:w2n i<=15728640)by lia;reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;[left|split;lia]].
all:destruct Fit as[Fit|[Z Bound]];[exact Fit|].
all:assert(Ei:i=n2w 0)by(rewrite<-(n2w_w2n i),Z;reflexivity);subst i.
all:assert(D:ordinaryDomain arr)by(match goal with H:ordinaryDomain(?a+n2w 0*n2w 16)%w|- _=>change(ordinaryDomain(a+n2w 0)%w)in H;rewrite(proj1 WORD_ADD_0)in H;exact H end).
all:pose proof(slice_cap arr n(n2w 16)Bound D Bn eq_refl)as A;change(w2n n*16<=251658240)in A;lia.
Qed.
End Slice.
End Qeso.
Module Qesp.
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
Import QbT QaP QeQ Qay QbM QT QN QQ Qds Qg3 Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import Qdm9 Qeso.
Section Items.
Variable F:Type.
Definition item_cost(size:N):N:=1000+count_steps size.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ye4,priced].
Theorem item_price(s:state 64 F) (a b:word 64):mapped s ->env_is s[(strlit "p",ValWord a);(strlit "len",ValWord b)] ->QbT.Ybq s(Yh guestFn_rlp_item) (item_cost(w2n b)).
Proof.
intros M Env;refine(goes_work F Qdm9.list_table 60 _ s _ _(Qdm9.list_table_ok F)M Env _).
intros w _;clear M Env.
unfold guestFn_rlp_item;open_step;unfold Qdm9.list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps(YiW(w2n ?p)0(w2n ?n)) |- _=>pose proof(YmqP p n)end;try solve[unfold count_steps,count_base,count_rate in*;lia].
all:tests;unfold count_steps,count_base,count_rate in*;numbers;lia.
Qed.
End Items.
End Qesp.
Module Qesq.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import Qdm9 Qeso.
Import alist.
Import QU Qa0Z Qesp.
Section Costs.
Variable F:Type.
Local Opaque evaluate source_work Yi.
Lemma YmqQ(s:state 64 F)p n:Ya s(strlit "p")p ->Ya s(strlit "len")n ->env_is s[(strlit "p",ValWord p);(strlit "len",ValWord n)].
Proof.
unfold Ya;intros P L x v u;cbn[assoc].
destruct(Yc8 x(strlit "p"))as[->|_];[congruence|].
destruct(Yc8 x(strlit "len"))as[->|_];congruence.
Qed.
Lemma YmqR(s:state 64 F)x sh f args q vs b ls rt val z j h k:extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->source_work YA b(set_locals ls(dec_clock s))=Some j ->source_work YA q(set_var x val(set_locals(locals s)z))=Some h ->source_work YA(DecCall x sh f args q)s=Some k ->k<=YA(DecCall x sh f args q)+j+h.
Proof.
intros A L E J H W;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite A,L in W;destruct(clock s=?0)eqn:Z; [change(Some(YA(DecCall x sh f args q)+0)=Some k)in W;injection W as<-;lia|].
rewrite E,J in W;cbn beta iota in W;destruct(andb _ _)eqn:B.
- rewrite H in W;change(Some(YA(DecCall x sh f args q)+(j+h))=Some k)in W;injection W as<-;lia.
- change(Some(YA(DecCall x sh f args q)+(j+0))=Some k)in W;injection W as<-;lia.
Qed.
Lemma YmqS(s:state 64 F)f p n b ls rt v z j fn shape cost:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "len",One)],(fn,shape)) -> (forall(u:state 64 F),mapped u ->env_is u[(strlit "p",ValWord p);(strlit "len",ValWord n)] ->QbT.Ybq u fn cost) ->mapped s ->lookup_code(code s)f[ValWord p;ValWord n]=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->source_work YA b(set_locals ls(dec_clock s))=Some j ->j<=cost.
Proof.
intros Fn Price M L E J;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
refine(Price _ _ _ _ _ _ E ltac:(discriminate)J).
- exact M.
- apply YmqQ;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Costs.
End Qesq.
Module Qesr.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ Qdd QhC QZ.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7j QWx Qa7 Qa0Z QyP QbJj.
Import QaP Qay QbM Qao Qa8 Qesq Qesp.
Local Opaque source_work.
Lemma list_price {F}(s t:state 64 F)arr idx p n ret k:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->evaluate(Yh guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_tx_list_item)s=Some k ->k<=item_cost(w2n n)+1000.
Proof.
intros M A I(P&N)Run Work.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfk3]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfk3))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(YgT _ _ _ R)as(a& ->);destruct(YgT _ _ _ S)as(b& ->).
pose proof(YlY _ _ _ _(Yvy s _ _ _ _ 16 A I)R)as W;change(memory s(YmG arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(YlY _ _ _ _(Yfk4 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
destruct(Yaz YA pc(set_locals ls(dec_clock s)))as[j J].
pose proof(YmqS F s _ p n _ _ _ _ _ _ _ _ _ item_lookup(fun u=>item_price F u p n)M Look Call J)as Cost.
pose proof(YI _ _ _ _ Call M)as Mz.
assert(Empty:@Ydq F(fun _=>None))by(intros ? ? ? ? ? _ X;discriminate X).
lazymatch type of Body with evaluate(?q,?st)=_=>destruct(Yaz YA q st)as[h H];let price:=eval vm_compute in(match Yda(fun _=>None)q with Some v=>v|None=>0 end)in pose proof(YdY _ Empty q price eq_refl st _ _ _ Mz Body ltac:(discriminate)H)as Tail end.
cbn[Yh guestFn_tx_list_item body]in Work.
lazymatch type of Work with source_work _(DecCall ?x ?sh ?f ?args ?q)_=_=>assert(Arg:extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n])by(change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfk3]=Some[ValWord p;ValWord n]);cbn[extra.OPT_MMAP];rewrite R,S;reflexivity);pose proof(YmqR F s x sh f args q _ _ _ _ _ _ _ _ _ Arg Look Call J H Work)as C;assert(FC:YA(DecCall x sh f args q)<=100)by(vm_compute;discriminate)end.
clear -C FC Tail Cost;lia.
Qed.
End Qesr.
Module Qess.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 Qk7 QrN Q8A QdXz Qdm8 QdY4.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import Qdm9 Qeso.
Import alist.
Import Qa0Z Qesp.
Import Qesq QVa Qesf.
Section Meter.
Variable F:Type.
Local Opaque evaluate Yi source_work.
Definition meter(s:state 64 F) (p:prog 64):N:=match source_work YA p s with Some n=>n|None=>0 end.
Lemma measured s p:source_work YA p s=Some(meter s p).
Proof. unfold meter;destruct(Yaz YA p s)as[j ->];reflexivity. Qed.
Lemma YmqT(s:state 64 F)x sh f args q vs b ls rt val z:extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->meter s(DecCall x sh f args q)<=YA(DecCall x sh f args q)+meter(set_locals ls(dec_clock s))b+meter(set_var x val(set_locals(locals s)z))q.
Proof. intros A L E;exact(YmqR F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A L E(measured _ _) (measured _ _) (measured _ _)). Qed.
Lemma YmqU s g eid arg q:eval s g=Some(ValWord(n2w 0)) ->meter s(Seq(If g(Raise eid arg)panLang.Skip)q)=1+(1+operand_steps g+1+meter s q).
Proof.
intros G;pose proof(measured s(Seq(If g(Raise eid arg)panLang.Skip)q))as W.
rewrite YaO in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W;rewrite G in W.
rewrite ?fix_clock_evaluate,(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
pose proof(measured s q)as T;rewrite YaO in T.
rewrite ?fix_clock_evaluate in W;cbn beta iota in W.
change(Yix 1(Yn4(Some(1+operand_steps g+1)) (work_layer YA(source_work YA)q s))=Some(meter s(Seq(If g(Raise eid arg)panLang.Skip)q)))in W.
rewrite T in W;injection W as W;exact(eq_sym W).
Qed.
Lemma YmqV(s t:state 64 F)a v:mapped s ->locals s=FEMPTY|++ [(strlit "arr",ValWord a);(strlit "i",ValWord(n2w 0));(strlit "width",ValWord(n2w 20))] ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return v),t) ->meter s(Yh guestFn_tx_fixed_bytes)<=2000.
Proof.
intros M L E.
pose proof(fixed_item_ok F _ _ _ YadN s _[ValWord a;ValWord(n2w 0);ValWord(n2w 20)] (fun _=>True)(fun _ _ k=>k<=2000)M(YB4 F s)L eq_refl(conj(fun _ _=>I)(fun _ _ _ H _ _=>H))_ _ _ E ltac:(discriminate)(measured _ _))as[w[_ Cost]].
exact Cost.
Qed.
End Meter.
End Qess.
Module Qest.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qesg QJ Qcg.
Definition YmqW:=match Yh guestFn_decode_access_list with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))))_)))=>q|_=>panLang.Skip end.
Local Opaque item_cost slices_cost.
  Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Definition repeat_cost:N:=10000+hash_step*slots_most.
Lemma YmqX {F} (u t:state 64 F) (arr cnt:word 64)j:let s:=set_var(strlit "slots")(panSem.RStruct[ValWord arr;ValWord cnt])u in mapped s ->evaluate(YmqW,s)=(None,t) ->source_work YA YmqW s=Some j ->j<=repeat_cost.
Proof.
cbv zeta;revert u t j.
assert(Price:forall vs w,List.length vs=List.length(List.map strlit["i";"recs";"addr"]) ->goes list_specs 60 YmqW((strlit "slots",panSem.RStruct[ValWord arr;ValWord cnt])::ZIP(List.map strlit["i";"recs";"addr"],vs))w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=repeat_cost) (fun _ _ _=>True)).
{ intros vs w L;destruct vs as[|i[|recs[|addr[|? ?]]]];try discriminate L;clear L.
set(kx:=fun _:N=>True).
assert(Hx:forall k,kx k)by(intros;exact I).
clearbody kx.
unfold YmqW,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try apply Hx.
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=4000+hash_step*slots_most)by nia.
apply kept_turn;[apply Hx|reduce;split;intro G].
all:mwalk;try apply Hx;try solve[unfold after,repeat_cost,hash_step in*;lia].
next_element In' j;unfold after,hash_step in*;lia.
}
intros u t j M Run J.
destruct(Yhso F u(List.map strlit["i";"recs";"addr"]))as(vs&L&En).
pose proof(@goes_sound F list_specs 60(list_specs_ok F)YmqW _ _ _ 0 _ _ _ _ M(@Yhsb F u _(strlit "slots") (panSem.RStruct[ValWord arr;ValWord cnt])En) (@YB4 F _) (Price vs _ L)None t j Run ltac:(discriminate)J)as Out.
rewrite N.add_0_l in Out;destruct Out as(l&w&_&_&Q);exact Q.
Qed.
End Qest.
Module Qesu.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q5X Q7j QWx Qa7 Qa0Z QyP QcGF.
Import QaP Qay QbM Qesq Qesp.
Local Opaque source_work.
Import QcGH Qesr Qess Qeso.
Local Opaque meter source_work.
Import Qest.
Lemma shaped_bind {F} name sh f es p(s t:state 64 F) :evaluate(DecCall name sh f es p,s)=(None,t) ->exists vs b ls rt val z u,shape_of val=sh/\ extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\ t=YcX s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:G;[|discriminate]. apply Bool.andb_true_iff in G as[G _];apply bool_decide_spec in G. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption||reflexivity.
Qed.
Lemma YmqY(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Definition slot_call:=DecCall(strlit "slots")(Comb[One;One])(strlit "rlp_list_to_slices") [RField 0(Var Local(strlit "sl"));RField 1(Var Local(strlit "sl"))]YbB5.
Definition list_call:=DecCall(strlit "sl")(Comb[One;One])(strlit "tx_list_item") [RField 0(Var Local(strlit "ent"));panLang.Const(n2w 1)]slot_call.
Lemma YmqZ {F}(s t:state 64 F)a n:mapped s ->FLOOKUP(locals s)(strlit "sl")=Some(panSem.RStruct[ValWord a;ValWord n]) ->evaluate(slot_call,s)=(None,t) ->meter F s slot_call<=10+slices_cost(w2n n)+repeat_cost.
Proof.
intros M A E;unfold slot_call in E|-*.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Sh&Args&Look&Call&K& ->).
pose proof(YmqT F s(strlit "slots")(Comb[One;One])_ _ YbB5 _ _ _ _ _ _ Args Look Call)as Bill.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;cbn in Args;injection Args as<-.
pose proof(YmqS F s _ a n _ _ _ _ _ _ _ _ _ slices_lookup(fun u=>slices_price F u a n)M Look Call(measured F _ _))as Price.
pose proof(YI _ _ _ _ Call M)as Mz.
destruct(YmqY val Sh)as(arr&cnt& ->).
pose proof(YmqX(set_locals(locals s)z)u arr cnt _ Mz K(measured F _ YbB5))as Last.
lazymatch type of Bill with _<= ?x+_+_=>assert(Small:x<=10)by(vm_compute;discriminate)end.
clear -Small Bill Price Last;lia.
Qed.
Lemma Ymqa {F}(s t:state 64 F)arr p n hi:mapped s ->FLOOKUP(locals s)(strlit "ent")=Some(panSem.RStruct[ValWord arr;ValWord(n2w 2)]) ->descriptor s arr(n2w 1)p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(list_call,s)=(None,t) ->meter F s list_call<=1020+item_cost(w2n n)+slices_cost hi+repeat_cost.
Proof.
intros M A D Fit B E;unfold list_call in E|-*.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&K& ->).
pose proof(YmqT F s(strlit "sl")(Comb[One;One])_ _ slot_call _ _ _ _ _ _ Args Look Call)as Bill.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yhm7 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in Call,Bill end.
assert(Ar:Ya c(strlit "arr")arr)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c(strlit "i")(n2w 1))by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(list_price c z _ _ _ _ _ _ M Ar Ix D Call(measured F _ _))as Price.
destruct(Yhm6 c z _ _ _ _ _ _ M Ar Ix D Fit B Call)as(a&m& -> &_&Hi).
pose proof(YI _ _ _ _ Call M)as Mz.
lazymatch type of K with evaluate(_,?st)=_=>pose proof(YmqZ st _ a m Mz ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)K)as Last end.
lazymatch type of Bill with _<= ?x+_+_=>assert(Small:x<=10)by(vm_compute;discriminate)end.
assert(Q:slices_cost(w2n m)<=slices_cost hi).
{ change(1000+(560+319*w2n m)+400*15728640<=1000+(560+319*hi)+400*15728640);lia. }
eapply N.le_trans;[exact Bill|].
eapply N.le_trans;[exact(N.add_le_mono _ _ _ _(N.add_le_mono _ _ _ _ Small Price)Last)|].
clear -Q;lia.
Qed.
End Qesu.
Module Qesv.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Qa0Z QyP Qar.
Import QaP Qay QbM Qesp.
Local Opaque source_work.
Import Q5z QcGH Qess Qeso.
Local Opaque meter source_work.
Lemma Ymqb {F} (s z u t:state 64 F)hp fp sp lo hi v(vs:list(panSem.v 64))pc ls sh:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord hp;ValWord(n2w 2)])),z) ->Yrp z hp 2 lo hi ->lookup_code Yi(strlit "tx_fixed_bytes")vs=Some(pc,(ls,sh)) ->mapped u ->memory u=memory z ->globals u=globals z ->evaluate(pc,u)=(Some(panSem.Return v),t) ->exists p n,descriptor t hp(n2w 1)p n/\lo<=w2n p/\ w2n p+w2n n<=hi.
Proof.
intros M A O E D L Mu U G Call.
destruct(YbBo _ _ _ _ _ _ M A O E)as(cnt&V&_&Room&Ptr&Ord&_).
injection V as V;subst cnt.
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
pose proof(YI _ _ _ _ E M)as Mz.
assert(Pu:YaH u(Yac hp(n2w 32))fp sp)by(unfold YaH;rewrite G;exact Ptr).
assert(Fit:forall a,w2n hp<=w2n a ->w2n a+8<=w2n hp+2*16 ->memory t a=memory z a).
{ intros a _ H.
destruct(YbC0(strlit "tx_fixed_bytes")_ _ _ _ u t _ a ltac:(vm_compute;reflexivity)L Mu Call _ _ _ Pu Ord ltac:(lia))as(_&_&_&_&K).
rewrite K,U;reflexivity. }
pose proof(descriptors_frame _ _ _ _ _ _ D ltac:(pose proof(w2n_lt(Yac hp(n2w 32)));lia)Fit)as D'.
destruct(D' 1 ltac:(lia))as(p&n&Dn&K&_&H).
exists p,n;auto.
Qed.
End Qesv.
Module Qesw.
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
Import QN QT.
Open Scope N_scope.
Import QaM QJ.
Local Opaque evaluate Yi.
Import QaC QQ.
Import Parameters SourceSemantics.
Import QVa ProtectedGlobal.
Import Q7j QWx Qa7 Qa0Z QyP Qar.
Import QaP Qay QbM Qesp.
Local Opaque source_work.
Import Qess Qeso.
Local Opaque meter source_work.
Import Qest Qesu Qesv.
Definition Ymqc:=DecCall(strlit "addr")One(strlit "tx_fixed_bytes") [RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]list_call.
Lemma Ymqd {F}(s z t:state 64 F)hp fp sp lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord hp;ValWord(n2w 2)])),z) ->Yrp z hp 2 lo hi ->hi<dimword 64 ->forall u:state 64 F,mapped u ->memory u=memory z ->globals u=globals z ->FLOOKUP(locals u)(strlit "ent")=Some(panSem.RStruct[ValWord hp;ValWord(n2w 2)]) ->evaluate(Ymqc,u)=(None,t) ->meter F u Ymqc<=3100+item_cost hi+slices_cost hi+repeat_cost.
Proof.
intros M A O E D B u Mu Mem Gl Ea Run;unfold Ymqc in Run|-*.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&v&fin&Args&Look&Call&Body& ->).
pose proof(YmqT F u(strlit "addr")One _ _ list_call _ _ _ _ _ _ Args Look Call)as Bill.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ea in Args;cbn in Args;injection Args as<-.
rewrite(proj1 Mu)in Look.
destruct(Ymqb s z(set_locals ls(dec_clock u))v hp fp sp lo hi _ _ _ _ _ M A O E D Look Mu Mem Gl Call)as(p&n&Dn&L&Fit).
unfold lookup_code in Look;rewrite YadN in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YmqV F st v hp val Mu eq_refl Call)as Price end.
pose proof(YI _ _ _ _ Call Mu)as Mv.
lazymatch type of Body with evaluate(_,?st)=_=>assert(En:FLOOKUP(locals st)(strlit "ent")=Some(panSem.RStruct[ValWord hp;ValWord(n2w 2)]))by(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ea);pose proof(Ymqa st fin hp p n hi Mv En Dn Fit B Body)as Last end.
lazymatch type of Bill with _<= ?x+_+_=>assert(Small:x<=80)by(vm_compute;discriminate)end.
assert(Q:item_cost(w2n n)<=item_cost hi).
{ change(1000+(560+319*w2n n)<=1000+(560+319*hi));lia. }
eapply N.le_trans;[exact Bill|].
eapply N.le_trans;[exact(N.add_le_mono _ _ _ _(N.add_le_mono _ _ _ _ Small Price)Last)|].
clear -Q;lia.
Qed.
End Qesw.
Module Qesx.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ QQ Qdd QhC QZ.
Import Parameters SourceSemantics.
Import QVa ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Qa0Z QyP QaWX Qar QcGF.
Import QaP Qay QbM Qao Qesq Qesp.
Local Opaque source_work.
Import Qess Qeso.
Local Opaque meter source_work.
Import Qest.
Import Qesw.
Definition record_fee hi:=3300+2*item_cost hi+2*slices_cost hi+repeat_cost.
Example access_binds:exists sh1 e1 a1 sh2 e2 a2,YBB=DecCall(strlit "it")sh1(strlit "rlp_item")Yhm3(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)Ymqc))).
Proof. do 6 eexists;reflexivity. Qed.
Theorem Ymqe {F}(s t:state 64 F)hp fp sp i arr cnt lo hi j:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Yrp s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->evaluate(YBB,s)=(None,t) ->source_work YA YBB s=Some j ->j<=record_fee hi.
Proof.
intros M Ptr O I Lst Desc Ic Hi E Wk.
destruct access_binds as(sh1&e1&a1&sh2&e2&a2&Shape);rewrite Shape in E,Wk.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
lazymatch type of Body with evaluate(?q,_)=_=>pose proof(YmqT F s(strlit "it")sh1 _ _ q _ _ _ _ _ _ Args Look Call)as Bill;pose proof(measured F s(DecCall(strlit "it")sh1(strlit "rlp_item")Yhm3 q))as BillEq;rewrite Wk in BillEq;injection BillEq as ->end.
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhm2 0)=Some(ValWord(YmG arr i))).
{ cbn[Yhm2 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold YmG,Yg1.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhm2 8)=Some(ValWord(YmG arr i+n2w 8)%w)).
{ cbn[Yhm2 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold YmG,Yg1.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold Yhm3 in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhm2 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhm2 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(YgT _ _ _ R)as(a0& ->);destruct(YgT _ _ _ S)as(b0& ->).
pose proof(YlY _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(YlY _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
pose proof(YmqS F s _ src bytes _ _ _ _ _ _ _ _ _ item_lookup(fun u=>item_price F u src bytes)M Look Call(measured F _ _))as Price.
rewrite(proj1 M)in Look.
destruct(YaAl src bytes val hi(YaAk src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbC0(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body,Bill end.
destruct(Yhm1 _ _ _ _ _ _ Body)as(G&Body1).
lazymatch type of Body1 with evaluate(?q,_)=_=>rewrite(YmqU F st1 _ e1 a1 q G)in Bill end.
destruct(Yhn _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
lazymatch type of Body2 with evaluate(?q,_)=_=>pose proof(YmqT F st1(strlit "ent")sh2 _ _ q _ _ _ _ _ _ Args2 Look2 Call2)as Bill2 end.
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
pose proof(YmqS F st1 _ payload size _ _ _ _ _ _ _ _ _ slices_lookup(fun u=>slices_price F u payload size)M1 Look2 Call2(measured F _ _))as Price2.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2,Bill2,Price2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2,Bill2 end.
destruct(Yhm1 _ _ _ _ _ _ Body2)as(G2&Body3).
rewrite(YmqU F st2 _ e2 a2 Ymqc G2)in Bill2.
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
pose proof(Ymqd c2 z2 u2 n1 fp sp(w2n payload) (w2n payload+w2n size)M1 P1 O1 Call2 D2 ltac:(lia)st2 M2 eq_refl eq_refl Ea Body3)as Last.
lazymatch type of Bill with _<= ?x+_+(1+(1+operand_steps ?g+1+_))=>assert(Small:x+operand_steps g<=90)by(vm_compute;discriminate)end.
lazymatch type of Bill2 with _<= ?x+_+(1+(1+operand_steps ?g+1+_))=>assert(Small2:x+operand_steps g<=90)by(vm_compute;discriminate)end.
pose proof(N.le_trans _ _ _ Bill2(N.add_le_mono _ _ _ _(N.add_le_mono _ _ _ _(N.le_refl _)Price2) (N.add_le_mono _ _ _ _(N.le_refl _) (N.add_le_mono _ _ _ _(N.le_refl _)Last))))as Fee2.
eapply N.le_trans;[exact Bill|].
eapply N.le_trans;[exact(N.add_le_mono _ _ _ _(N.add_le_mono _ _ _ _(N.le_refl _)Price) (N.add_le_mono _ _ _ _(N.le_refl _) (N.add_le_mono _ _ _ _(N.le_refl _)Fee2)))|].
clear -Small Small2 Span Fit.
unfold record_fee,item_cost,slices_cost,Qdm8.count_steps,Qdm8.count_rate in*;lia.
Qed.
Eval vm_compute in(record_fee 2952790016/72+1).
End Qesx.
Module Qesy.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import QjB QVa Qdo ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z Qao Qay QbM QeQ QaP Qbn Qds QdXz Qdm8 QdY4 QdmA Qesf Qesg Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcz Qcg QdW8 QdmB Qesh QdfQ QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf QdW7 Qesh Qds Qesk.
  Import Qesn Qesx.
Definition repeat_cost:N:=Eval vm_compute in record_fee 2952790016.
Lemma Ymqf {F}(s t:state 64 F)j i arr cnt:mapped s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n i<w2n cnt ->YmqN s arr cnt ->evaluate(YBB,dec_clock s)=(None,t) ->source_work YA YBB(dec_clock s)=Some j ->j<=repeat_cost.
Proof.
intros M I L Ic(p&hp&fp&sp&lo&hi&P&Ptr&O&Desc&Hi&_)Run W.
pose proof(Ymqe(dec_clock s)t hp fp sp i arr cnt lo hi j M Ptr O I L Desc Ic Hi Run W)as R.
pose proof(proj1(proj2 O))as Limit;change(w2n hp<=2952790016)in Limit.
eapply N.le_trans;[exact R|];change(record_fee hi<=record_fee 2952790016).
unfold record_fee,Qesp.item_cost,Qeso.slices_cost,count_steps,count_rate;lia.
Qed.
Definition entry_rate:N:=Eval vm_compute in(YA(While YS3 YBB)+repeat_cost)/72+1.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YKK entry_rate 0).
Local Abbreviation loop:=(While YS3 YBB).
Definition loop_steps:N:=YA loop.
Lemma entry_fits:loop_steps+repeat_cost<=entry_rate*72.
Proof. vm_compute;discriminate. Qed.
Lemma below_count(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YS3=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YS3,YBf in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Local Opaque entry_rate record_step repeat_cost.
Section Body.
Variable guard:exp 64.
Variable body:prog 64.
Hypothesis Below:forall(s:state 64 F)i arr cnt v,Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Hypothesis Work:@Yb1 F YA body record_step.
Hypothesis Again:forall(s t:state 64 F)j i arr cnt,mapped s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n i<w2n cnt ->YmqN s arr cnt ->evaluate(body,dec_clock s)=(None,t) ->source_work YA body(dec_clock s)=Some j ->j<=repeat_cost.
Hypothesis Keep:forall(s u:state 64 F)arr cnt i,mapped s ->Ya s(strlit "i")i ->w2n i<w2n cnt ->YmqN s arr cnt ->evaluate(body,dec_clock s)=(None,u) ->YmqN u arr cnt.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+32<=room s.
Hypothesis Fl:floor_ok body=true.
Hypothesis Ex:ordinary_or_raise body=true.
Hypothesis St:nested_stride(strlit "i")body=Some 1.
Hypothesis Fr:QaN.framed(strlit "lst")body=true.
Hypothesis Fits:YA(While guard body)+repeat_cost<=entry_rate*72.
Theorem body_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->YmqN s arr cnt ->paid s(While guard body) (2*YA(While guard body)+record_step+entry_rate*(40*m)).
Proof.
induction m as[|m IH]using N.peano_ind;intros s i M H I L Left Tab r t k E good W;unfold spare.
all:assert(Zero:forall r0:option(panSem.result 64),spare 0 r0=0)by(intros[[]|];reflexivity).
all:change(match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>0 end)with(spare 0 r);rewrite Zero.
all:rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
all:pose proof(evaluate_eqn(While guard body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
all:destruct(eval s guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
all:destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
all:assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
all:pose proof(Below s i arr cnt v I L G Nz)as Lt.
{ lia. }
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(Yaz YA body(dec_clock s))as[j J].
pose proof(Work(dec_clock s)_ _ _ M B nt J)as Pay.
pose proof(YdS body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaO,J in W.
pose proof(Ys8 body Ex _ _ _ B)as Exit.
destruct res as[res|].
- destruct res;cbn[Qf0.YaBY]in Exit;try contradiction;cbn[Ykh]in W;injection W as<-;injection E0 as -> ->;(split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low1&_);apply(N.mul_le_mono_l _ _ entry_rate)in Low1);lia|first[discriminate|intros _;exact(proj2(Low eq_refl))]]).
- cbn[Ykh]in W;destruct(Yaz YA(While guard body)u)as[h Hw].
pose proof(Again s u j i arr cnt M I L Lt Tab B J)as Repeated.
pose proof(Shrinks(dec_clock s)None u M H B(or_introl eq_refl))as Smaller;change(room(dec_clock s))with(room s)in Smaller.
assert(Iu:Ya u(strlit "i")(i+n2w 1)%w).
{ pose proof(YhI(strlit "i")body 1 St(dec_clock s)i I)as Next;rewrite B in Next;exact Next. }
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt])).
{ rewrite(QaN.Ybg _ body Fr _ _ _ B Logic.I);exact L. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 cnt);lia).
destruct(IH u _(YI _ _ _ _ B M)(proj2(Low eq_refl))Iu Lu ltac:(rewrite Ei;lia) (Keep s u arr cnt i M I Lt Tab B)_ _ _(eq_sym E0)good Hw)as(X&Y).
rewrite Zero in X;rewrite Hw in W;injection W as<-;split;[|exact Y].
assert(entry_rate*(room u+32)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Smaller).
replace(40*N.succ m)with(40*m+40)by lia;rewrite N.mul_add_distr_l in*;lia.
Qed.
End Body.
Theorem loop_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->YmqN s arr cnt ->paid s loop(2*loop_steps+record_step+entry_rate*(40*m)).
Proof.
refine(body_credit YS3 YBB below_count(record_work F) (@Ymqf F) (@YmqO F) (Yl8f F)_ _ _ _ entry_fits arr cnt m).
all:vm_compute;reflexivity.
Qed.
End Records.
Print entry_rate.
End Qesy.
Module Qesz.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import QjB Qdo ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QcGF Qao Qay QbM QeQ QaP Qbn Qds QdXz Qdm8 QdY4 QdmA Qesf Qesg Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcz Qcg QdW8 QdmB Qesh QdfQ QdfR QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf QdJv QdW7 Qesh Qds Qesk.
  Import Qesl QdW8.
Definition entry_rate:N:=Eval vm_compute in(YA(While YS3 grants_round)+grant_step)/232+1.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YKK entry_rate 0).
Local Abbreviation loop:=(While YS3 grants_round).
Definition loop_steps:N:=YA loop.
Lemma entry_fits:loop_steps+grant_step<=entry_rate*232.
Proof. vm_compute;discriminate. Qed.
Lemma below_count(s:state 64 F)i arr cnt v:Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s YS3=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Proof.
intros I Lst G Nz;unfold YS3,YBf in G;cbn[eval]in G;rewrite I,Lst in G;cbn[ValWord asm.word_cmp]in G.
change(Some(ValWord(if word_lo i cnt then n2w 1 else n2w 0))=Some(ValWord v))in G;rewrite word_lo_w2n in G.
destruct(N.ltb_spec(w2n i)(w2n cnt));[assumption|injection G as<-;contradiction].
Qed.
Local Opaque entry_rate grant_step.
Section Body.
Variable guard:exp 64.
Variable body:prog 64.
Hypothesis Below:forall(s:state 64 F)i arr cnt v,Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->eval s guard=Some(ValWord v) ->v<>n2w 0 ->w2n i<w2n cnt.
Hypothesis Work:@Yb1 F YA body grant_step.
Hypothesis Again:forall(s t:state 64 F)j,mapped s ->evaluate(body,s)=(None,t) ->source_work YA body s=Some j ->j<=grant_step.
Hypothesis Shrinks:forall(s:state 64 F)r u,mapped s ->has_heap s ->evaluate(body,s)=(r,u) ->r=None \/r=Some panSem.Continue ->room u+96<=room s.
Hypothesis Fl:floor_ok body=true.
Hypothesis Ex:ordinary_or_raise body=true.
Hypothesis St:nested_stride(strlit "i")body=Some 1.
Hypothesis Fr:QaN.framed(strlit "lst")body=true.
Hypothesis Fits:YA(While guard body)+grant_step<=entry_rate*232.
Theorem body_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s(While guard body) (2*YA(While guard body)+grant_step+entry_rate*(136*m)).
Proof.
induction m as[|m IH]using N.peano_ind;intros s i M H I L Left r t k E good W;unfold spare.
all:assert(Zero:forall r0:option(panSem.result 64),spare 0 r0=0)by(intros[[]|];reflexivity).
all:change(match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>0|_=>0 end)with(spare 0 r);rewrite Zero.
all:rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
all:pose proof(evaluate_eqn(While guard body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
all:destruct(eval s guard)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
all:destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
all:assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
all:pose proof(Below s i arr cnt v I L G Nz)as Lt.
{ lia. }
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(Yaz YA body(dec_clock s))as[j J].
pose proof(Work(dec_clock s)_ _ _ M B nt J)as Pay.
pose proof(YdS body(dec_clock s)u res Fl M H B)as Low;change(room(dec_clock s))with(room s)in Low.
rewrite<-YaO,J in W.
pose proof(Ys8 body Ex _ _ _ B)as Exit.
destruct res as[res|].
- destruct res;cbn[Qf0.YaBY]in Exit;try contradiction;cbn[Ykh]in W;injection W as<-;injection E0 as -> ->;(split;[cbn[owed resumes];try(destruct(Low eq_refl)as(Low1&_);apply(N.mul_le_mono_l _ _ entry_rate)in Low1);lia|first[discriminate|intros _;exact(proj2(Low eq_refl))]]).
- cbn[Ykh]in W;destruct(Yaz YA(While guard body)u)as[h Hw].
pose proof(Again(dec_clock s)u j M B J)as Repeated.
pose proof(Shrinks(dec_clock s)None u M H B(or_introl eq_refl))as Smaller;change(room(dec_clock s))with(room s)in Smaller.
assert(Iu:Ya u(strlit "i")(i+n2w 1)%w).
{ pose proof(YhI(strlit "i")body 1 St(dec_clock s)i I)as Next;rewrite B in Next;exact Next. }
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt])).
{ rewrite(QaN.Ybg _ body Fr _ _ _ B Logic.I);exact L. }
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YMP;pose proof(Yi8 cnt);lia).
destruct(IH u _(YI _ _ _ _ B M)(proj2(Low eq_refl))Iu Lu ltac:(rewrite Ei;lia)_ _ _(eq_sym E0)good Hw)as(X&Y).
rewrite Zero in X;rewrite Hw in W;injection W as<-;split;[|exact Y].
assert(entry_rate*(room u+96)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Smaller).
replace(136*N.succ m)with(136*m+136)by lia;rewrite N.mul_add_distr_l in*;lia.
Qed.
End Body.
Theorem loop_credit arr cnt m:forall(s:state 64 F)i,mapped s ->has_heap s ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->w2n cnt<=w2n i+m ->paid s loop(2*loop_steps+grant_step+entry_rate*(136*m)).
Proof.
refine(body_credit YS3 grants_round below_count(grant_work F) (fun s t j M E J=>grant_work F s None t j M E ltac:(discriminate)J) (Yl8g F)_ _ _ _ entry_fits arr cnt m).
all:vm_compute;reflexivity.
Qed.
Lemma return_paid(s:state 64 F):mapped s ->has_heap s ->paid s YG7(YA YG7).
Proof.
intros M H;apply YlNo;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YG7 in*;rewrite YaO in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Definition loop_flat:N:=20+(1+((2*loop_steps+grant_step)+YA YG7)).
Definition tables_flat:N:=20+(84+loop_flat).
Definition list_flat:N:=100+(slices_cost+tables_flat).
Local Opaque slices_cost.
Theorem Ymqg(s:state 64 F):mapped s ->has_heap s ->paid s(Yh guestFn_decode_authorizations)list_flat.
Proof.
intros M H;change(Yh guestFn_decode_authorizations)with(YlNx grants_round 120);unfold YlNx,YlNw.
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate slices_cost(strlit "lst")_ _ _ _(slices_cost+tables_flat)s _ _ _(N.le_add_r _ _)M H)_); [| | |unfold list_flat;assert(YA(YlNx grants_round 120)<=100)as Q by(vm_compute;discriminate);unfold YlNx,YlNw in Q;lia].
- intros ps b rt D;rewrite slices_lookup in D;injection D as<- <- <-;exact(slices_price F).
- vm_compute;reflexivity.
- intros vs b ls rt sl mid j A L Call J Mm Hm;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call,J end.
pose proof(slices_price F c0 _ _ _ M Call ltac:(discriminate)J)as Pj.
assert(Sh:List.map(shape_of(a:=64))vs=[One;One]).
{ cbn[extra.OPT_MMAP]in A;destruct(eval s _)as[v1|]in A;[|discriminate A];destruct(eval s _)as[v2|]in A;[|discriminate A];injection A as<-;apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape;inversion Shape as[|? ? ? ? S1 R1];inversion R1 as[|? ? ? ? S2 R2];cbn in S1,S2;cbn[List.map];rewrite<-S1,<-S2;reflexivity. }
destruct(YmqL c0 mid vs sl M H eq_refl Sh Call)as(a&n& -> &Few&Sm);change(room c0)with(room s)in Sm.
exists(tables_flat+entry_rate*(16*w2n n));split;[|assert(entry_rate*(room mid+16*w2n n)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Sm);rewrite N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YBf=Some(ValWord n))by(unfold bound,YBf;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n*n2w 120)%w=120*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 120:word 64))with 120;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate 84(strlit "recs")_ _ _ _(84+loop_flat+entry_rate*(16*w2n n))bound _ _ _ ltac:(lia)Mm Hm)_); [| | |unfold tables_flat;assert(YA(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w 120)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7)))<=20)by(vm_compute;discriminate);lia].
+exact YlO1.
+vm_compute;reflexivity.
+intros vs2 b ls2 rt rv z j2 A2 L2 Alloc J2 Mz Hz;cbn[extra.OPT_MMAP eval]in A2;rewrite Cnt in A2;injection A2 as<-.
rewrite C in L2;unfold lookup_code in L2;rewrite YkZ0 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(c1:=st)in Alloc,J2 end.
pose proof(YlO1 _ _ _ YkZ0 c1 _ _ _ Mm Alloc ltac:(discriminate)J2)as Pj2.
assert(N1:Ya c1(strlit "n")(n*n2w 120)%w)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(alloc_takes c1 z _ rv Mm Hm N1 Alloc)as(Tk&_);change(room c1)with(room mid)in Tk;rewrite Size in Tk.
exists(loop_flat+entry_rate*(136*w2n n));split;[|assert(entry_rate*(room z+120*w2n n)<=entry_rate*room mid)by(apply N.mul_le_mono_l;exact Tk);change(room bound)with(room mid);replace(136*w2n n)with(120*w2n n+16*w2n n)by lia;rewrite !N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(st1:=st)in*end.
refine(YV3 _ _ _ _ _ _(YlNs entry_rate 0 _ _ _ _(1+((2*loop_steps+grant_step+entry_rate*(136*w2n n))+YA YG7))st1 _ Mz Hz)_); [|unfold loop_flat;assert(YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7))<=20)by(vm_compute;discriminate);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(entry:=st)in*end.
refine(seq_here entry_rate 0 loop YG7 _ _ entry _ _ Mz Hz).
*refine(loop_credit a n(w2n n)entry(n2w 0)Mz Hz _ _ ltac:(lia)).
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*intros u _ Mu Hu;exact(return_paid u Mu Hu).
Qed.
Theorem Ymqh root(start:state 64 F):Ybt entry_rate root start(Yh guestFn_decode_authorizations)list_flat.
Proof.
intros s _ M H r t k E Nt W;destruct(Ymqg s M H r t k E Nt W)as(X&Y);split;[|exact Y].
destruct r as[[]|];cbn[spare]in X;lia.
Qed.
End Records.
Definition list_flat_value:=Eval vm_compute in list_flat.
Print entry_rate. Print list_flat_value.
End Qesz.
Module Qet0.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import QjB QVa Qad ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z QyP QaWX Qar QcGF Qao Qay QbM QeQ QaP Qds QdXz Qdm8 QdY4 QdmA Qesf Qesg Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Q5z Qiw Qad Qcz Qcg QdW8 QdmB Qesh QdfQ QdfR QdfS.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf QdJv QdW7 Qesh Qds Qesk.
Import Qesn Qesy Qar QyP Q5z Qiw QaWX.
Section Records.
Context {F:Type}.
Local Abbreviation paid:=(YKK entry_rate 0).
Local Abbreviation loop:=(While YS3 YBB).
Local Opaque entry_rate.
Lemma return_paid(s:state 64 F):mapped s ->has_heap s ->paid s YG7(YA YG7).
Proof.
intros M H;apply YlNo;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W0.
unfold YG7 in*;rewrite YaO in W0;cbn[work_layer]in W0;injection W0 as<-;lia.
Qed.
Definition loop_flat:N:=20+(1+((2*loop_steps+record_step)+YA YG7)).
Definition tables_flat:N:=20+(84+loop_flat).
Definition list_flat:N:=100+(slices_cost+tables_flat).
Local Opaque slices_cost.
Theorem records_credit(s:state 64 F)hp fp sp src len:mapped s ->has_heap s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->paid s(Yh guestFn_decode_access_list)list_flat.
Proof.
intros M H P0 O0 Ps Ls Lim;change(Yh guestFn_decode_access_list)with(YlNx YBB 24);unfold YlNx,YlNw.
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate slices_cost(strlit "lst")_ _ _ _(slices_cost+tables_flat)s _ _ _(N.le_add_r _ _)M H)_); [| | |unfold list_flat;assert(YA(YlNx YBB 24)<=100)as Q by(vm_compute;discriminate);unfold YlNx,YlNw in Q;lia].
- intros ps b rt D;rewrite slices_lookup in D;injection D as<- <- <-;exact(slices_price F).
- vm_compute;reflexivity.
- intros vs b ls rt sl mid j A L Call J Mm Hm;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite slices_lookup in L;destruct(_&&_)%bool eqn:Shape in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call,J end.
pose proof(slices_price F c0 _ _ _ M Call ltac:(discriminate)J)as Pj.
assert(Sh:List.map(shape_of(a:=64))vs=[One;One]).
{ cbn[extra.OPT_MMAP]in A;destruct(eval s _)as[v1|]in A;[|discriminate A];destruct(eval s _)as[v2|]in A;[|discriminate A];injection A as<-;apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape;inversion Shape as[|? ? ? ? S1 R1];inversion R1 as[|? ? ? ? S2 R2];cbn in S1,S2;cbn[List.map];rewrite<-S1,<-S2;reflexivity. }
destruct(YmqL c0 mid vs sl M H eq_refl Sh Call)as(a&n& -> &Few&Sm);change(room c0)with(room s)in Sm.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c0 mid hp fp sp src len _ M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
injection Sl as -> <-.
destruct(YbBo c0 mid _ _ _ _ M P0 O0 Call)as(n' &Sl&Bnd&Start&At&Ord&_).
injection Sl as<-.
exists(tables_flat+entry_rate*(16*w2n n));split;[|assert(entry_rate*(room mid+16*w2n n)<=entry_rate*room s)by(apply N.mul_le_mono_l;exact Sm);rewrite N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(proj1 Mm).
assert(Cnt:eval bound YBf=Some(ValWord n))by(unfold bound,YBf;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n*n2w 24)%w=24*w2n n).
{ change(w2n n<=31104957928)in Few;unfold word_mul;change(w2n(n2w 24:word 64))with 24;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
refine(YV3 _ _ _ _ _ _(bind_credit entry_rate 84(strlit "recs")_ _ _ _(84+loop_flat+entry_rate*(16*w2n n))bound _ _ _ ltac:(lia)Mm Hm)_); [| | |unfold tables_flat;assert(YA(DecCall(strlit "recs")One(strlit "alloc")[Panop Mul[YBf;panLang.Const(n2w 24)]](Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7)))<=20)by(vm_compute;discriminate);lia].
+exact YlO1.
+vm_compute;reflexivity.
+intros vs2 b ls2 rt rv z j2 A2 L2 Alloc J2 Mz Hz;cbn[extra.OPT_MMAP eval]in A2;rewrite Cnt in A2;injection A2 as<-.
rewrite C in L2;set(p:=Yac hp(n2w(w2n n*16)))in*.
destruct(YAE _ _ _ _(dec_clock bound)z p fp sp rv C At Ord L2 Alloc)as(Rv&Room&Ptr&Ok&AllocMem).
unfold lookup_code in L2;rewrite YkZ0 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(c1:=st)in Alloc,J2 end.
pose proof(YlO1 _ _ _ YkZ0 c1 _ _ _ Mm Alloc ltac:(discriminate)J2)as Pj2.
assert(N1:Ya c1(strlit "n")(n*n2w 24)%w)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(alloc_takes c1 z _ rv Mm Hm N1 Alloc)as(Tk&_);change(room c1)with(room mid)in Tk;rewrite Size in Tk.
exists(loop_flat+entry_rate*(40*w2n n));split;[|assert(entry_rate*(room z+24*w2n n)<=entry_rate*room mid)by(apply N.mul_le_mono_l;exact Tk);change(room bound)with(room mid);replace(40*w2n n)with(24*w2n n+16*w2n n)by lia;rewrite !N.mul_add_distr_l in*;lia].
lazymatch goal with|-YKK _ _ ?st _ _=>set(st1:=st)in*end.
refine(YV3 _ _ _ _ _ _(YlNs entry_rate 0 _ _ _ _(1+((2*loop_steps+record_step+entry_rate*(40*w2n n))+YA YG7))st1 _ Mz Hz)_); [|unfold loop_flat;assert(YA(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq loop YG7))<=20)by(vm_compute;discriminate);lia].
intros v V;cbn[eval]in V;injection V as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(entry:=st)in*end.
assert(Tab:YmqN entry hp n).
{ exists p,(Yac p(n*n2w 24)%w),fp,sp,(w2n src),(w2n src+w2n len).
rewrite Size,N.mul_comm in Room.
refine(conj _(conj Ptr(conj Ok(conj _(conj _(conj Room Start)))))).
- unfold entry,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Rv;reflexivity.
- unfold Yrp,descriptor;change(memory entry)with(memory z);rewrite AllocMem;exact D0.
- lia. }
refine(seq_here entry_rate 0 loop YG7 _ _ entry _ _ Mz Hz).
*refine(loop_credit hp n(w2n n)entry(n2w 0)Mz Hz _ _ ltac:(lia)Tab).
-- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- unfold entry,st1,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
*intros u _ Mu Hu;exact(return_paid u Mu Hu).
Qed.
End Records.
End Qet0.
Module Qet1.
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
Import QaP QeQ QU Qay QbM Qao QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ QnR Q8A QdXz Qdm8 QdY4 QdmA QdmB Qesf.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qa8 Qbx Qesg QJ QkT Qe4 Quq Qpk Qar Qcz Qcg Qvu QdJv Qesh QdW8 Q7t QdJq Qa4x QdW9 Qesi QdQo QdQp Qff QdJu.
  Local Open Scope hol_string_scope.
Import QdmA QdmB Qesf Qesg Qesh Qesi.
Import Qar QU.
Definition Ymqi {F} root(start:state 64 F):=forall s,reached root start(Yh guestFn_decode_access_list)s ->exists hp fp sp src len,YaH s hp fp sp/\YbD hp fp sp/\ Ya s(strlit "p")src/\Ya s(strlit "len")len/\w2n src+w2n len<=w2n hp.
Definition decode_rate:N:=Eval vm_compute in Qesy.entry_rate.
Definition Ymqj:=YkYI|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost) |+ (strlit "rlp_item",item_cost) |+ (strlit "rlp_list_to_slices",slices_cost) |+ (strlit "decode_blob_hashes",hashes_price).
Definition reader_names:=List.map strlit["rlp_decode_fully";"tx_fixed_bytes";"tx_list_item";"tx_bytes_item";"tx_to_item";"tx_scalar_item"].
Definition list_prices:=YaI(List.fold_left YkO1 reader_names Ymqj).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition grants_flat:N:=Eval vm_compute in 2*YA(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=Qvu.paid_quote C(Ym4 list_prices 0)list_prices(Ybh l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in Qet0.list_flat.
Definition grants_paid:N:=Eval vm_compute in Qesz.list_flat_value.
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(Ym4 list_prices 0)list_prices(Ybh l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst YamS.
Definition versioned_round:=snd YamS.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YA(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YA(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YAb).
Local Opaque list_prices.
Lemma list_prices_sound F:@Ydq F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices;apply YkO4;unfold Ymqj.
refine(YlX _ _ _ _ _ _ _ hashes_decl(hashes_work F)).
refine(YlX _ _ _ _ _ _ _ slices_decl(slices_price F)).
refine(YlX _ _ _ _ _ _ _ item_decl(item_price F)).
refine(YlX _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YlX _ _ _ _ _ _(YkYJ F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok Yl8o=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Y8I:True/\Qesz.entry_rate<=decode_rate/\ YA(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:True/\ True/\ loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\ wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\ loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\ loop_quote hashes_rate[]rounds_flat YAb=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:Yhi root start list_prices.
Proof. intros f ps body sh n D Q;exact(Ydr _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->Ybt C root start q n ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg Q E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:YcM C root start(Ybh l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Ybt C root start p k.
Proof.
intros Rt Rg E;refine(Qvu.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Hypothesis Sites:Ymqi root start.
Lemma records_ok:Ybt decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof.
intros s R M H r t k E Nt W.
destruct(Sites s R)as(hp&fp&sp&src&len&A&O&P&L&B).
destruct(Qet0.records_credit s hp fp sp src len M H A O P L B r t k E Nt W)as(X&Y).
split;[|exact Y].
change(k+owed Qesy.entry_rate r t<=Qet0.list_flat+Qesy.entry_rate*room s).
destruct r as[[]|];cbn[QdfQ.spare]in X;lia.
Qed.
Lemma grants_ok:Ybt decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof.
intros s R M H r t k E Nt W.
destruct(Qesz.Ymqh root start s R M H r t k E Nt W)as(X&Y);split;[|exact Y].
change(k+owed decode_rate r t<=Qesz.list_flat+decode_rate*room s).
pose proof(proj1(proj2 Y8I))as Le.
unfold owed in*;destruct(resumes r)eqn:Resume;[|nia].
pose proof(proj1(YdS(Yh guestFn_decode_authorizations)s t r ltac:(vm_compute;reflexivity)M H E Resume));nia.
Qed.
Lemma rlp_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:YcM decode_rate root start(Ybh rlp_rates))by exact(YkYr _ _ _ _ _ _ _ _ _ access_decl(YkYr _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:Yky(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Ybt decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkUv decode_rate _ _ _ root start(fun p n H=>YWd _ _ _ 0 list_env p n H)list_env(YkYr _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Ybt decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid Yl8o(YkYr _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl) (Yri _ root start Yl8o scan_known(proj2(proj2(proj2 round_floors))) (Ydr _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yl8w F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YVw(globals u)+400<=YVw(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YVw;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(Ytr s h H U),(Ytr u g G V);lia.
Qed.
Lemma rounds_ok:Ybt hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(YkYt decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Y8I))_).
intros s v r u _ M H _ _ E R.
destruct(YdS versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(YkyL(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Ybt hashes_rate root start YAb hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YAb hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.
Print hashes_rate. Print hashes_flat.
Print decode_rate. Print transaction_paid. Check @transaction_ok.
End Qet1.
Module Qet2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qak Qao Qay Qaj QbM QN QU QT QJ QY QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QbY QQG QcG5 QcG4.
Open Scope N_scope.
Theorem Ymqk {F} (s t:state 64 F)k:YyQ s ->code s=Yi ->evaluate(YdC,s)=(None,t) ->source_work YA YdC s=Some k ->exists(decode decode_end entry z:state 64 F)tx ret d j src len base,Ya decode(strlit "p")src/\Ya decode(strlit "len")len/\Yn s base/\w2n src+w2n len<=w2n base/\ evaluate(Yh guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\ source_work YA(Yh guestFn_decode_transaction)decode=Some d/\ memaddrs entry=memaddrs s/\ memaddrs decode=memaddrs s/\ code decode=code s/\ Yx decode=Yx s/\ Yx entry=Yx decode_end/\ Yx t=Yx z/\ evaluate(Yae,entry)=(Some(panSem.Return ret),z) /\ code entry=Yi/\ source_work YA Yae entry=Some j/\ reached YdC s Yae entry/\ k=Yai9+d+j.
Proof.
intros(arr&n&j0&pl&base&Arr&Ord&J0&Rows&Aren&Hp&Fit)C E W;unfold YdC in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_decode_transaction,decode))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(Y4I,?st)]=>set(cont:=st)in*end.
destruct(evaluate(Y4I,cont))as[o u]eqn:T;injection E as -> <-.
destruct(Yaz YA(Yh guestFn_decode_transaction)decode)as(d&D);rewrite D in W.
destruct(Yaz YA Y4I cont)as(h&H);rewrite H in W.
assert(Cc:code cont=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ B);exact C).
destruct(Yai8 _ _ _ Cc T H)as(entry&last&ret&j&Run&EntryDom&InMem&OutMem&Code&J&Rc& ->).
assert(Me:memaddrs entry=memaddrs s)by(rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert(Enter:entry_call s(strlit "decode_transaction")decode_args(Yh guestFn_decode_transaction)ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(Cont:reached YdC s Y4I cont)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof(reached_trans _ _ _ _ _ _ Cont Rc)as EntryReached.
destruct(Yhlh s arr n j0 pl vs Arr Ord J0 Rows Args)as(p&len& -> &End).
rewrite C in L.
destruct(ProofBatch0118.QcG4.Yhlb(dec_clock s)_ _ _ _ _ p len Fn L)as(P&Len).
exists decode,z,entry,last,v,ret,d,j,p,len,base;split;[exact P|split;[exact Len|split;[exact Hp|split;[lia|]]]].
repeat(split;[assumption||reflexivity|]);injection W as<-;change(YA YdC+(d+(12+j))=Yai9+d+j);unfold Yai9;lia.
Qed.
End Qet2.
Module Qet3.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX Qa7X QlY Q0m Qb3x Qs9 QbY.
  Import SiteTracker Qaq Qdkp Qkm QsI.
Theorem forward {F}(s u:state 64 F)c xs ls rt src n:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->lreach Yln s c u ->YJ c(strlit "decode_transaction_rlp")xs ->QJ.entry_call u(strlit "decode_transaction_rlp")xs YxM ls rt ->let entry:=set_locals ls(dec_clock u)in mapped entry/\globals entry=globals s/\ Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\Yth small entry.
Proof.
intros M Ps Ls At Site En.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&_&A)];[contradiction Site|].
destruct(QsI.lreach_dec _ _ _ _ _ _ _ A)as[(-> &_)|(w&_&B)];[contradiction Site|].
destruct(lreach_first _ _ _ _ B)as[(-> &_)|(p&z&Step&Q)];[contradiction Site|].
inversion Step;subst;[|exfalso;exact(Yfj _ _ _ _ _ _ Q Site eq_refl)].
destruct(lreach_first _ _ _ _ Q)as[(-> & ->)|(p&z&Edge&Rest)].
2:{ inversion Edge;subst;exfalso;exact(Yfj _ _ _ _ _ _ Rest Site eq_refl). }
destruct Site as[_<-];destruct En as(vs&Args&L&_).
lazymatch type of Args with OPT_MMAP(eval ?st)_=_=>set(caller:=st)in*end.
assert(C:code caller=Yi)by apply M.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YxM,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L';intros;subst ls rt|discriminate L'].
pose proof(YcMv small Yenx caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
split;[exact M|split;[reflexivity|]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
Qed.
End Qet3.
Module Qet4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf Qab.
Import Parameters.
Import Qana Qanb QanY Qant Qat QG Qaq QJ SiteTracker Qav.
Open Scope N_scope.
Import Qanx Qany.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao3 Qao0 QafC QcT QeS QcK.
Import Qoj QSs.
Local Abbreviation block:=(Yh guestFn_decode_transaction_rlp).
Local Abbreviation replay:=(Yh guestFn_decode_access_list).
Local Abbreviation outer:=(Yh guestFn_decode_transaction).
Local Definition shape(p:prog 64):bool:=match p with DecCall a _ f _(DecCall b _ _ _ _)=>if bool_decide(a=strlit "lst") &&bool_decide(b=strlit "recs")then Yj2 p replay else false|_=>false end.
Definition family:=Eval vm_compute in YjQ outer.
Definition Ymql(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "decode_transaction_rlp")|_=>false end.
Example family_checked:forallb(YaD Ymql(in_list family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example calls_known:forallb(YaD(fun _=>false)(in_list family))(functions guestAst)=true/\excludes_site(fun _=>false)(in_list family)outer=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaD mark allow)(functions guestAst)=true ->code h=Yi ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(Yy5 mark allow Table p s q u(YN _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YJ c f args ->allow f=true.
Proof.
destruct c;cbn[YJ excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Lemma Ymqm {F}(d:state 64 F)c x args:code d=Yi ->reached outer d c x ->YJ c(strlit "decode_transaction_rlp")args ->lreach outer d c x.
Proof.
intros C At Call;destruct(YOu _ _ _ _ At)as[L|(a&v&f&xs&b&ls&rt&R&Here&En&In)];[exact L|exfalso].
pose proof(call_allowed _ _ _ _ _(excluded_inside _ _ _ _ _ _(proj1 calls_known)C(proj2 calls_known)R)Here)as A.
pose proof(YN _ _ C _ _ R)as Cv.
pose proof(YeI Ymql(in_list family)family_checked v f xs b ls rt Cv En A)as Body.
assert(Mk:Ymql c=true)by(destruct c;cbn in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(excluded_inside _ _ _ _ _ _ family_checked(Cv:code(set_locals ls(dec_clock v))=Yi)Body(Y8 _ _ _ _ In))as Bad.
destruct c;cbn[excludes_site]in Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma Ymqn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition named(f:funname):=bool_decide(f=strlit "decode_access_list").
Local Example origin_checked:forallb(Yrq shape named)(functions guestAst)=true/\ forallb(YaD(Yiw shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ guest_callers(strlit "decode_access_list")=[strlit "decode_transaction_rlp"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem Ymqo {F}(start entry:state 64 F):code start=Yi ->reached outer start replay entry ->exists p s xs bindings rt site caller args ls sh,lreach outer start p s/\YJ p(strlit "decode_transaction_rlp")xs/\ QJ.entry_call s(strlit "decode_transaction_rlp")xs block bindings rt/\ lreach block(set_locals bindings(dec_clock s))site caller/\ YJ site(strlit "decode_access_list")args/\QJ.entry_call caller(strlit "decode_access_list")args replay ls sh/\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D&Parents&Names).
destruct(Ygm shape(fun _=>false)named D Parents outer start entry replay C eq_refl eq_refl At ltac:(vm_compute;reflexivity))as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YOu _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Ygi _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(Ygi _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdPG(functions guestAst)name params pc r(strlit "decode_access_list")args DF A)as Owner.
change(List.In name(guest_callers(strlit "decode_access_list")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite Ymqn in Decl;injection Decl as _<- _.
exists p,s,xs,bindings;eexists;exists q,u,args,ls,sh;split;[exact(Ymqm _ _ _ _ C Earlier Call)|split;[exact Call|split;[exact Act|auto]]].
Qed.
End Qet4.
Module Qet5.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Qa0Z QyP Qar.
Import QcGH.
Definition Ymqp {F}(en:state 64 F):=exists hp fp sp src len,YaH en hp fp sp/\YbD hp fp sp/\ Ya en(strlit "p")src/\Ya en(strlit "len")len/\w2n src+w2n len<=w2n hp.
Theorem Ymqq {F}(s:state 64 F)hp fp sp arr kk cnt lo hi pc ls sh ret mid ls2 sh2:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->Yrp s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->QJ.entry_call s(strlit "tx_list_item")[Var Local(strlit "arr");Var Local(strlit "k")]pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),mid) ->let bound:=set_var(strlit "al")ret(set_locals(locals s)mid)in QJ.entry_call bound(strlit "decode_access_list") [RField 0(Var Local(strlit "al"));RField 1(Var Local(strlit "al"))]YbBc ls2 sh2 ->Ymqp(set_locals ls2(dec_clock bound)).
Proof.
intros M Ptr O A K Desc Kc Hi(vs&Args&L&_)Call bound(vs2&Args2&L2&_).
pose proof(w2n_lt hp)as Hfit.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite Yhm7 in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(Yhm6 c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbC0(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
unfold bound in*;clear bound;set(bound:=set_var(strlit "al")(panSem.RStruct[ValWord a;ValWord m])(set_locals(locals s)mid))in*.
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yi)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite Yhm8 in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <-|discriminate L2'].
assert(B:w2n a+w2n m<=w2n n1)by lia.
exists n1,fp,sp,a,m;refine(conj P1(conj O1(conj _(conj _ B)))).
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qet5.
Module Qet6.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 Qa0Z QyP Qar.
Import Q1G.
Import Qet5 SiteTracker Qkm Qaq Qdkp.
Local Abbreviation decode:=(strlit "decode_access_list").
Theorem Ymqr {F} (s x:state 64 F)c args ls rt hp fp sp arr kk cnt lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->Yrp s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->lreach(Seq YCk after_access)s c x ->YJ c decode args ->QJ.entry_call x decode args YbBc ls rt ->Ymqp(set_locals ls(dec_clock x)).
Proof.
intros M A O Ar K D Ic Hi L Site En.
assert(La:lreach YCk s c x).
{ destruct(lreach_first _ _ _ _ L)as[(-> &_)|(q&u&Step&Q)];[contradiction Site|].
inversion Step;subst;[exact Q|exfalso;exact(Yfj _ _ _ _ _ _ Q Site ltac:(vm_compute;reflexivity))]. }
assert(Lb:lreach YbCj s c x).
{ destruct(lreach_first _ _ _ _ La)as[(-> &_)|(q&u&Step&Q)];[contradiction Site|].
unfold YCk in Step;inversion Step;subst.
destruct(negb _)in Q;[exact Q|exfalso;exact(Yfj _ _ _ _ _ _ Q Site eq_refl)]. }
destruct(Yfy _ _ _ _ _ _ _ _ Lb)as[(-> &_)|(b&ps&sh&v&mid&Call&R&_&_&Rest)].
- destruct Site as[Bad _];discriminate Bad.
- destruct(Yfy _ _ _ _ _ _ _ _ Rest)as[(-> & ->)|(_b&_ps&_sh&_v&_mid&_&_&_&_&No)].
+destruct Site as[_<-];exact(Ymqq s hp fp sp arr kk cnt lo hi b ps sh v mid ls rt M A O Ar K D Ic Hi Call R En).
+exfalso;exact(Yfj _ _ _ _ _ _ No Site ltac:(vm_compute;reflexivity)).
Qed.
End Qet6.
Module Qet7.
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
Import QN QT QY.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO QgI Qiw Qf0 Qar Q5z QtU QbX Qa7X QA7 QlY Qa0a QyP QaWX QaN.
Import Qb3w QcGE Q0m QcGK SiteTracker Qkm Qaq Qdkp Qeer QdNZ QkC.
Local Abbreviation decode:=(strlit "decode_access_list").
Example tx_at:cut_at(YfK "tx")decode YxM=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YPo).
Proof. reflexivity. Qed.
Example YY3:cut_at(YfK "lst")decode YPo=Some(DecCall(strlit "lst")(Comb[One;One])YbBY[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]after_slices).
Proof. reflexivity. Qed.
Theorem Ymqs {F}(s target:state 64 F)site inputs hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->lreach YxM s site target ->YJ site decode inputs ->exists(second:state 64 F)tx h cnt fp sp,reached YxM s after_slices second/\ lreach after_slices second site target/\mapped second/\ Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\ FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\ Yrp second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\ YaH second(Yac h(n2w(w2n cnt*16)))fp sp/\YbD(Yac h(n2w(w2n cnt*16)))fp sp/\ w2n h+w2n cnt*16<=w2n(Yac h(n2w(w2n cnt*16))) /\ (forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room Reach Site.
destruct(Ylw4 _ _ _ _ tx_at s target _ _ Reach Site)as(a&Path1&L1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as R1.
pose proof(proj2(YklQ _ _ _ _ _ _ Path1 _ tx_alloc_keys))as Slots1.
assert(Arenas:YZ s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof Path1 as E0;rewrite Sh in E0.
destruct(path_seq _ _ _ _ _ _ E0 eq_refl)as(tmp&Gd&_);pose proof(YhmD _ _ _ _ _ Gd)as G0;intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbDb _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(YlT _ _ _ _ R1);apply M|rewrite(YbH _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yfy _ _ _ _ _ _ _ _ L1)as[(-> &_)|(pc&ls&rt&v&allocated&En&Alloc&Sx&Sy&Tail)].
{ destruct Site as[Bad _];discriminate Bad. }
pose proof En as(vs&Args&L&_).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with lreach _ ?st _ _=>set(first:=st)in*end.
assert(R2:reached YxM s YPo first)by(eapply reached_child;[exact R1|eapply continuation_run;eassumption]).
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(Ylw4 _ _ _ _ YY3 first target _ _ Tail Site)as(b&Path2&L2).
pose proof(QY.reached_trans _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Path2))as Rb.
pose proof(proj2(YklQ _ _ _ _ _ _ Path2 _ slices_decoder_path))as Slots.
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ Rb);apply M|rewrite(YbH _ _ _ _ Rb);apply M]).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDb _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfY7(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
  destruct after_tx_alloc_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&e2&sh3&e3&g1&rest1&g2&er&ea&st3a&st3b&eg&ega&Sh2&Fp&Fl&Fr&_).
pose proof Path2 as Q;rewrite Sh2 in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&_&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&_&Q6).
destruct(path_seq _ _ _ _ _ _ Q6 eq_refl)as(y&Disp&Q7).
destruct(path_seq _ _ _ _ _ _ Q7 eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUE _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaN.Ybg _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaN.Ybg _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybr _ _ _ _ St1)as(K1&_);destruct(Ybr _ _ _ _ St2)as(K2&_).
destruct(Ybr _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YI _ _ _ _ St2(YI _ _ _ _ St1(YI _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(Yenv x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAq st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
  destruct(Yfy _ _ _ _ _ _ _ _ L2)as[(-> &_)|(fn&params&sh&out&mid&En2&Slices&Sx2&Sy2&Body)].
{ destruct Site as[Bad _];discriminate Bad. }
pose proof En2 as(args&SliceArgs&Look&_).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbBY with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(Ycmi c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBo c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2&_).
injection Eq as<-.
lazymatch type of Body with lreach _ ?st _ _=>set(second:=st)in*end.
assert(R3:reached YxM s after_slices second)by(eapply reached_child;[exact Rb|eapply continuation_run;eassumption]).
assert(M2:mapped second)by exact(YI _ c _ _ Slices Mb).
exists second,hp0,(Yac hp0(n2w 400)),cnt,f,sp';split;[exact R3|split;[exact Body|split;[exact M2|]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(Yenw second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End Qet7.
Module Qet8.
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
Import QN QT QY.
Open Scope N_scope.
Import QU QaM Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX Qa7X Q1G QlY QyP Qb3w Q0m Qb3x QcGG QcGH Qs9 QcA.
Example after_slices_shape:exists sh er ea rest2,after_slices=Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst"))) (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\ spine_framed(strlit "arr")YbCk(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbCk after_slices 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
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
Import QN QT QY.
Open Scope N_scope.
Import QU QaM Qa5 QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qbb.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 Qa0Z QyP Qar.
Import QcGH Q1G.
Import Qet5 SiteTracker Qkm Qaq Qdkp Qeer.
Local Abbreviation decode:=(strlit "decode_access_list").
Import QdNZ QkC QTd QcGK Qet6 Qet7.
Lemma arm_k {F}(s x:state 64 F)c args:mapped s ->lreach(Seq YCk after_access)s c x ->YJ c decode args ->exists kk,Ya s(strlit "k")kk.
Proof.
intros M L Site.
assert(La:lreach YCk s c x).
{ destruct(lreach_first _ _ _ _ L)as[(-> &_)|(q&u&Step&Q)];[contradiction Site|].
inversion Step;subst;[exact Q|exfalso;exact(Yfj _ _ _ _ _ _ Q Site ltac:(vm_compute;reflexivity))]. }
assert(Lb:lreach YbCj s c x).
{ destruct(lreach_first _ _ _ _ La)as[(-> &_)|(q&u&Step&Q)];[contradiction Site|].
unfold YCk in Step;inversion Step;subst.
destruct(negb _)in Q;[exact Q|exfalso;exact(Yfj _ _ _ _ _ _ Q Site eq_refl)]. }
destruct(Yfy _ _ _ _ _ _ _ _ Lb)as[(-> &_)|(b&ps&sh&v&mid& (vs&Args&Look&_) &_)].
- destruct Site as[Bad _];discriminate Bad.
- clear L;rename Look into L;rename s into pre.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yhm7 in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(YfI vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.
Theorem Ymqt {F}(s target:state 64 F)site inputs ls rt hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Yth small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->lreach YxM s site target ->YJ site decode inputs ->QJ.entry_call target decode inputs YbBc ls rt ->Ymqp(set_locals ls(dec_clock target)).
Proof.
intros M P0 O0 W0 Ps Ls Room Reach Site En.
destruct(Ymqs s target site inputs hp0 fp0 sp0 src n M P0 O0 Ps Ls Room Reach Site)as(second&tx&h&cnt&fp&sp&R3&Body&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yac h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
assert(Cut:cut_at YbCk decode after_slices=Some(Seq YCk after_access))by reflexivity.
destruct(Ylw4 _ _ _ _ Cut second target site inputs Body Site)as(pre&Path3&Chain).
pose proof(QY.reached_trans _ _ _ _ _ _ R3(cut_path_reaches _ _ _ _ _ Path3))as R.
pose proof(proj2(YklQ _ _ _ _ _ _ Path3 _ after_slices_keys))as Slots3.
destruct(YcMy small Yenx YxM s after_slices second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfS _ _ _ _ _ Path3)as(z&Run&Same).
destruct(YeoB second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaH pre hp fp sp)by(unfold YaH in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
  destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfY8 _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhmD _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfY7(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
  assert(Dp:Yrp pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(arm_k pre target site inputs Mp Chain Site)as(kk&K).
pose proof(Kr kk K).
exact(Ymqr pre target site inputs ls rt hp fp sp h kk(w2n cnt) (w2n src) (w2n src+w2n n)Mp Pp O2 Arr K Dp ltac:(lia)ltac:(lia)Chain Site En).
Qed.
End Qet8.
Module Qet9.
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
Import QN QT QU QQ QaN QaQ Qad Qae QJ QG QaT Qlc QbY Qak Qac Qar QaF1 QiF Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJa Qdqq QB1 Qdqr Qcg Qcz Qdtr.
Import QQG QlY.
Lemma Ymqu {F} (s:state 64 F)hp fp sp src len:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->Qet1.Ymqi Yln s.
Proof.
intros M A O P L Room z At.
destruct(Qet4.Ymqo _ _(proj1 M)At)as(p&u&xs&bs&rt&site&caller&args&ls&sh&Way&Call&Enter&Path&Here&En& ->).
destruct(Qet3.forward s u p xs bs rt src len M P L Way Call Enter)as(Md&G&Ps&Ls&Good).
assert(A1:YaH(set_locals bs(dec_clock u))hp fp sp)by(unfold YaH;rewrite G;exact A).
exact(Qet8.Ymqt _ _ _ _ _ _ hp fp sp src len Md A1 O Good Ps Ls Room Path Here En).
Qed.
Lemma discounted C D a b ov p q r i j k:D<=C ->q+400<=p ->i+D*q<=a+D*p ->j+C*r<=b+C*q ->k=ov+i+j ->k+C*r<=ov+a+b-(C-D)*400+C*p.
Proof. intros CD Grow I J Eq;pose proof(N.mul_le_mono_l _ _(C-D)Grow);nia. Qed.
  Definition row_fee C b:=Yai9+Qet1.transaction_paid+b-(C-Qet1.decode_rate)*400.
Lemma row_paid {F} (start st u:state 64 F)C b:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdC st ->evaluate(YdC,st)=(None,u) -> (forall en,reached YdC st Yae en ->YyQ st) ->has_heap st ->Qet1.decode_rate<=C ->Ybt C YdC st Yae b ->YdR C st YdC(row_fee C b).
Proof.
intros M B U P At Run Bound Hs CD Pay r t k E Nt W.
rewrite Run in E;injection E as<- <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVJ start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
assert(Inputs:YyQ st).
{ destruct(YaiA st u k(proj1 Ms)Run W)as(_&_&entry0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Re&_).
exact(Bound entry0 Re). }
destruct(Qet2.Ymqk st u k Inputs(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&src&len&base&Src&Len&Base&Room&Dec&Dw&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&Jw&To&Sum).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(YcqR decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) & (_&Top&_) &Grow1&_).
assert(Hd:has_heap decode)by(unfold has_heap;rewrite G1;exact Hs).
unfold Yn in Base,Ph;rewrite Ph in Base;injection Base as<-.
pose proof(Ymqu decode h fp sp src len Md Pd Ord Src Len Room)as Loc.
destruct(Qet1.transaction_ok _ _ Loc decode(reached_root _ _)Md Hd _ _ _ Dec ltac:(discriminate)Dw)as(X&Y).
assert(He:has_heap entry)by(unfold has_heap;rewrite G2;exact(Y eq_refl)).
destruct(Pay entry To(path_mapped _ _ _ _ Ms To)He _ _ _ Tx ltac:(discriminate)Jw)as(A&Z).
split;[|intros _;unfold has_heap;rewrite G3;exact(Z eq_refl)].
cbn[owed resumes]in X,A|-*.
unfold room in X,A|-*;rewrite G1 in X;rewrite G2 in A;rewrite G3.
apply(discounted C Qet1.decode_rate Qet1.transaction_paid b Yai9(room st)(room dend)(room z)d j k CD);[|exact X|exact A|exact Sum].
change(w2n h1<=w2n Yy)in Top.
rewrite(Ytr st h Ph ltac:(lia)),(Ytr dend h1 H1 Top);lia.
Qed.
End Qet9.
Module QetA.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
Import Qak Qcg QbY QQG QcG5 QcG4 QQ Qae QCZ.
Open Scope N_scope.
  Lemma Ymqv {F} C root(start:state 64 F)key sh f args q a b: (forall s vs body ls rt,reached root start(DecCall key sh f args q)s ->mapped s ->has_heap s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YdR C(set_locals ls(dec_clock s))body a) ->Ybt C root start q b ->Ybt C root start(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P s vs body ls rt Re M H Args L)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
destruct(andb _ _)eqn:Sh;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)o2 y h Qe)as(X2&Y2); [injection E as<- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as<- <-;injection W as<-;split;[lazymatch goal with|-context[owed C o2 ?w]=>change(owed C o2 w)with(owed C o2 y)end;nia|exact Y2].
Qed.
Lemma Ymqw {F} C root(start:state 64 F)b:Qet1.decode_rate<=C -> (forall s,reached root start YdC s ->YyQ s) ->Ybt C root start Y4I b ->Ybt C root start YdC(YA YdC+(Qet1.transaction_paid+b)).
Proof.
intros Rate All Q;refine(Ymqv C root start _ _ _ _ _ _ _ _ Q).
intros s vs body ls rt Re M H Args L.
destruct(All s Re)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
destruct(Yhlh s arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
rewrite(proj1 M)in L.
destruct(ProofBatch0118.QcG4.Yhlb(dec_clock s)_ _ _ _ _ p len Fn L)as(P&Len).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
set(en:=set_locals ls(dec_clock s)).
pose proof(Qet9.Ymqu en old fp sp p len M Ptr OrdA P Len ltac:(lia))as Loc.
exact(YGH Qet1.decode_rate C en(Yh guestFn_decode_transaction)Qet1.transaction_paid Rate ltac:(vm_compute;reflexivity)M H(Qet1.transaction_ok _ _ Loc en(reached_root _ _)M H)).
Qed.
End QetA.
Module QetB.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ Qac Qak QvP Qh5 QyK.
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
Import Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qaw Qah Qti QmH QEL QRP QGg QFF QnE Qb8 Qcrt QEQ QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 Qd5 QSB Qcsy Qcss QvG QHx QzJ QbL QaI.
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
Import QG QN Qai QQ QaM Qb8 Qcb QcJ Qak QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 Qaw Qah Qac QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import QyK.
Import Qby QaQ QdO Qan Qah QQ QG QN QJ QaT Qat Qas Qab QU Qac ProtectedGlobal Qaw QT QaM Qak QFu QET Qh5 SiteTracker QbX Qcb Qr5 QvP Qb8 Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qd5 Qdi QaA Qavb Qavn Qa9 QhA Qdc QbW QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QQG QaX QnE QWA QPM Qb1J Qcl Qcn QcR Qej QrC QdDl Qd9S Qcy Qb6 QbL QdDm Qai QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QnE QrC QQG QbY.
Open Scope N_scope.
Import QbW QPM QLe QSB Qd5 Qdi Qak QaA QaI.
Open Scope N_scope.
Theorem Ymqx input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YdC sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaM b/\lower<=clock b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\ globals sys=globals b/\memory sys=memory b/\ FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)Site eq_refl)as(head&Loop&Edge).
pose proof(YBG _ _ _ _ Edge)as HeadCut.
destruct(YcpF start head M Loop)as(init&j&Seen&Prefix).
pose proof(Yas _ _ _ _(Y1U _ _ _ Prefix))as Ti.
destruct(Yhnt input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaM b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaM b YjF b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(Yas _ _ _ _ Rsys)as Tsb.
destruct(Yhnq input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
Definition Ymqy(start:state 64 HostMemory.HostMemory):=forall iter,reached QG.entry_call start YdC iter ->YyQ iter.
Theorem Ymqz:covered_starts(fun _ _ s0 k=>Ymqy(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
intros iter At.
assert(Site:reached QG.entry_call start YdC(Ycw 2 iter))by exact(Yg3 2 _ _ _ _ At).
assert(Time:0+1+1<=clock(Ycw 2 iter))by(change(0+1+1<=clock iter+2);lia).
destruct(Ymqx input ctxt s0(k+2)_(0+1+1)D U1 P1 Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&_&_&_&_&_&Pl&Sw&Low&Cat).
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(_&_&Span).
exact(proj1(Span _ Time Site)).
Qed.
End QetB.
Module QetC.
Import Qao.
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
Import Qat Qa9 QaQ QaM Qcv QY QJ Qab QQ Qak QvP Qh5 Qaf.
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
Import Qhv Qsj QA2 QlT Qyj QC6 Qnx QGg QFF QaW QfA Qyp QqO QPI QuY QSB QvG QY QkV.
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
Import QG QN QQ QaM QqO QcJ Qak QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG Qc4 QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ Qaf QY QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM Qnx Qar Qak QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qc4 Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 Qay Qao QaP.
Import QaX QaW QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY QdOu QdOv QdOt QdOy QdpI Qcg Qff QdOx QdPO QjS Qfl QdLF QdPP Qak QbY QFv QdPb QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5 QdWn.
Import QdWp Qvu QdWx Qcz QCZ QhT.
Import QdWz Qdz9 Qdtr QKA QdVh QenY Qenb.
Import QdcF QeoK.
  Import Qdpt QdqD QdU0 QdqU QeoQ QdqZ Qdqc.
  Definition way_price loops c l p:=exit_price(YJX loops c)c(Ybh l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YJX Ybh.
Theorem way_table_ok loops c names:Yhi root start c ->Ykre root start loops ->forall l m,YcM C root start(Ybh l) ->way_table loops c l names=Some m ->YcM C root start(Ybh m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(Ywp C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlJW _ c(Ybh l)C root start(YUx root start loops c E L)E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=((strlit "state_restore",QdXh.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y5O)::check_list).
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite QdjX.decl_modexp;reflexivity. Qed.
Lemma band_modexp {F} root(start:state 64 F):Ybt band_tx_rate root start(Yh guestFn_pre_modexp)QeoR.modexp_paid.
Proof.
intros s R M H;refine(YGH QeoR.lean_rate band_tx_rate s _ _ _ _ M H(QeoR.direct_exp root start s R M H));vm_compute;[discriminate|reflexivity].
Qed.
Definition pre_seed:list(mlstring*N):=(strlit "pre_modexp",QeoR.modexp_paid)::((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",Qeo4.capped_flat)]).
Import QcZ Qdqf.
Definition tail_tx:=(strlit "state_restore",QFh.YIf)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yjj tail_tx) []Yjy with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yjj tail_tx) []Yjy=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import QeoU QdbW Qck QfF.
Definition early_rows:=Eval vm_compute in match way_table[] (Yjj sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yjj sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match Ymjx sign_tx early_rows with Some n=>n|None=>0 end.
Lemma launch_checked:Ymjx sign_tx early_rows=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match Ymjy prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:Ymjy prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.
Lemma tail_position:QeoV.stop_at 6%nat creation_body=Yjy.
Proof. reflexivity. Qed.
Definition creation_quote:=QeoV.Yb4d 10%nat tail_fee(YJX[] (Yjj sign_tx)) (Yjj sign_tx) (Ybh depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yjj sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yjj sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import Qdqe Qdqf.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Ykpn p then true else Ykq6 p.
Definition live_fee(p:prog 64):=if warm_mark p then QdqD.warm_price else if Ykpn p then QdqD.slots_price else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YJX tx_loops(Yjj sign_tx)) (Yjj sign_tx) (Ybh pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yjj sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YZ6(row_price[] (Yjj sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YA YbgB+(merge_base+0)+exit_fee).
Import QesZ.
Definition small_entry:=Eval vm_compute in 1+(YA Ybb+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qesd Qesb.
Definition small_quote:=Qesd.surcharge band_tx_rate small_entry pre_plain(Yjj sign_tx) (Ybh pre_rows).
Import Qese Qar.
Definition first_op:=Qc4.fresh_tx_call.
Definition later_op:=Ydv false.
Definition first_quote:=row_price[] (Yjj sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YZ6 first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YZ6(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 511000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb band_tx_rate credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qesd.surcharge Yjj Ysn message_rows row_table way_table exit_price row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
Theorem both_local:Ymq3 QG.entry_call start ->(forall x,reached QG.entry_call start Yae x ->YZ x) ->List.Forall(YaW QG.entry_call start)Ysn ->Ybt band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qeo4.capped_flat ->row_counts start ->Ykre QG.entry_call start tx_loops ->YbZ QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->YbZ QG.entry_call start(Yh guestFn_state_restore)QdXh.capped_restore_price -> (forall u,reached QG.entry_call start Yjy u ->YbZ Yjy u(Yh guestFn_state_restore)QFh.YIf) -> (forall sys s,reached QG.entry_call start Yae sys ->reached Yae sys merge_program s ->QbT.Ybq s merge_program Y5O) -> (forall sys,reached QG.entry_call start Yae sys ->Ybt band_tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total) ->Ybt band_tx_rate QG.entry_call start YMZ del_paid_price ->forall x,reached QG.entry_call start Yae x ->mapped x ->has_heap x ->cheap_destroys Yae x -> (forall p,reached Yae x QaH.preparation p ->YbZ QaH.preparation p(Yh guestFn_state_restore)QFh.YIf) -> (forall s en,reached Yae x Ycj s ->reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdbW.pairs_ok(Yh guestFn_frame_start)en) ->forall d,Ybt band_tx_rate Yae x YcTh(low_builder+low_both*d) ->YbZ Yae x merge_program(merge_base+merge_byte*d) ->YdR credit_rate x Yae(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx Destroy PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(YaW Yae x)sign_tx).
{ apply List.Forall_cons;[refine(QdPb.put_given _ _ _ _ _ _(YktA _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt6(YktA _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykt7 _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(Ylcx _ _ _ M Rx);apply Ylcc;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yae x sign_tx Gl)as E.
assert(Seed:YcM band_tx_rate Yae x(Ybh pre_seed))by exact(YktG _ _ _ _ _ _ _ port_decl(band_modexp Yae x) (YktG _ _ _ _ _ _ _ Yl1e(Frames x Rx) (YktG _ _ _[]_ _ _ Yfud(YlS _ _ _ _ _ _ _ Rx Rows) (YktH _ _ _)))).
pose proof(way_table_ok band_tx_rate Yae x[] (Yjj sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:YcM band_tx_rate Yae x(Ybh depth_rows)).
{ refine(Ywp band_tx_rate Yae x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(Ymk4 band_tx_rate sign_tx early_rows prep_fee launch_fee message_fee Yae x(YN _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc7 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Ybt band_tx_rate Yae x Yjy tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(YaW Yjy u)tail_tx).
{ apply List.Forall_cons.
- refine(QdPb.put_given _ _ _ _ _ _(Quick u(reached_trans _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YktB _ _ _ _ Hit a). }
pose proof(YBK _ _ _ Special)as ET.
exact(YlJW _ _ _ band_tx_rate Yjy u(YUx _ _[]_ ET(List.Forall_nil _))ET(YktH _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:YcM band_tx_rate Yae x(Ybh create_rows)).
{ refine(Ywp _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(QeoV.prefix_ok 10%nat tail_fee _ _ _ band_tx_rate Yae x(YUx _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok band_tx_rate Yae x[] (Yjj sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ybt band_tx_rate Yae x p(live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Ykt4 as(_&R2&R3&_);destruct Ykt5 as(_&_&_&S4&S5&_).
pose proof(YBK QG.entry_call start Ysn G)as Orig.
assert(Empty:Ykre QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QdxR.YlmA band_tx_rate start Loops s Rs). }
destruct(Ykpn p)eqn:Sl.
{ pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QdxR.YlmB band_tx_rate start Loops s Rs). }
pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl8M in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ybt band_tx_rate Yae x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ybh pre_rows)400%nat band_tx_rate Yae x(YUx Yae x tx_loops(Yjj sign_tx)E(YktE _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ybt band_tx_rate Yae x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ybt band_tx_rate Yae x short_exit exit_fee).
{ exact(Ykrf band_tx_rate Yae x[] (Yjj sign_tx) []short_exit exit_fee E(List.Forall_nil _) (YktH _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ybt band_tx_rate Yae x merge_exit(small_exit+merge_byte*d)).
{ eapply Y1S;[refine(paid_seq _ _ _ YbgB short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof Ykt7 as D;rewrite H in D;injection D as ->.
exact(Yri band_tx_rate Yae x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbgB;lia. }
eapply Y1S;[refine(paid_seq _ _ _ Ybb merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Ykt8 as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YA Ybb+(low_builder+0)+small_exit)).
unfold Ybb,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ybt c Yae x first_op first_cost).
{ intro c;exact(Ykrf c Yae x[] (Yjj sign_tx) []first_op first_cost E(List.Forall_nil _) (YktH _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ymq3 Yae x).
{ intros pp uu h rr;exact(Hot pp uu h(reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qesd.surcharge_ok band_tx_rate small_entry pre_plain(Yjj sign_tx) (Ybh pre_rows)Yae x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ybt credit_rate Yae x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YGH band_tx_rate credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(Ymq9 credit_rate Yae x first_op later_op first_cost(later_cost+both_bytes*d)first_cost(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QdVh.
Definition both_rate:=credit_rate+both_bytes.
Definition cont_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat)].
Definition cont_flat:=Eval vm_compute in match row_price[] (Yjj Ysn)cont_rows Y4I with Some n=>n|None=>0 end.
Definition both_iteration_flat:=Eval vm_compute in(YA YdC+(Qet1.transaction_paid+cont_flat)).
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma cont_computed:YZ6(row_price[] (Yjj Ysn)cont_rows Y4I)cont_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:QetB.Ymqy start ->List.Forall(YaW QG.entry_call start)Ysn ->Ybt both_rate QG.entry_call start Yae small_flat ->Ybt both_rate QG.entry_call start YdC both_iteration_flat.
Proof.
intros Inputs G P.
refine(QetA.Ymqw both_rate QG.entry_call start cont_flat ltac:(vm_compute;discriminate)Inputs _).
refine(Ykrf both_rate QG.entry_call start[] (Yjj Ysn)cont_rows Y4I cont_flat(YBK _ _ _ G) (List.Forall_nil _)_(some_value _ _ cont_computed)).
exact(YktG _ _ _ _ _ _ _ Ykt9 P(YktH _ _ _)).
Qed.
End Transaction.
Print both_iteration_flat.
Print both_iteration_flat.
End QetC.
Module QetD.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QcH Qdd QkC QCB QZ QT Qag QU Qb1K Qb1M Qb1c Qb1Z Qan Qc0 Qdc QaI QcB QaM QQ QaZ QJ Qa5 QY QN Qau Qat Qae Qa9 Qak Qh5 QaA Qwe Qad.
Open Scope N_scope.
Import alignment.
Import Qmv.
Local Opaque Yi guestAst evaluate.
Local Abbreviation lo:=(n2w 88:word 64).
Lemma Ymr0 {F}(s6 s7:state 64 F)mv tx ev n:Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->Ya s6(strlit "tx")tx ->w2n tx+208<=w2n mv ->w2n mv+176<dimword 64 ->Yl s6 tx 200=panSem.Word n ->evaluate(YejZ,s6)=(None,s7) ->Yl s7 mv 96=panSem.Word n.
Proof.
intros Lm Le Lt Below Fit Cell Run;rewrite call_branch_shape in Run.
change(m_chain Yejf)with(Seq(Y77 32(YNz 152))(Seq(Y77 88(YNz 192))(Seq(Y77 96(YNz 200))(m_chain(List.skipn 3 Yejf)))))in Run.
destruct(Ya5 _ _ _ _ Run)as(x1&R1&T1);destruct(Ya5 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya5 _ _ _ _ T2)as(x3&R3&T3).
assert(Lw:forall k(s:state 64 F)v,eval s(YNz k)=Some v ->exists w,v=ValWord w)by(intros k s v E;exact(YgT s _ v E)).
destruct(Yeje s6 x1 32 _ mv R1 Lm(fun v E=>Lw 152 _ v E))as(w1&_&K1&_&_&L1&_).
destruct(Yeje x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lm) (fun v E=>Lw 192 _ v E))as(w2&_&K2&_&_&L2&_).
destruct(Yeje x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lm) (fun v E=>Lw 200 _ v E))as(w3&E3&_&P3&_&L3&_).
assert(Lx:locals x3=locals s6)by congruence.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yejf) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yejf List.skipn List.In]in In;unfold Ya in Le.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(YgT s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Lx,Le in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yejh _ x3 s7 mv T3 ltac:(rewrite Lx;exact Lm)Wd)as(K&_).
unfold Yl in*;rewrite K,P3.
2:{ intros o e In E;cbn[Yejf List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia. }
assert(T:Ya x2(strlit "tx")tx)by(unfold Ya;rewrite L2,L1;exact Lt).
pose proof(YlY x2 _ _ _(Ybj x2(strlit "tx")tx(n2w 200)T)E3)as Q.
assert(Far:forall o,o<=88 ->(tx+n2w 200)%w<>(mv+n2w o)%w)by(intros o O E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia).
rewrite K2,K1 in Q by(apply Far;lia);rewrite Cell in Q;symmetry;exact Q.
Qed.
Lemma Ymr1 {F}(s6 s7:state 64 F)mv ev:code s6=Yi ->Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->w2n mv+176<dimword 64 ->evaluate(YRs,s6)=(None,s7) ->Yl s7 mv 96=panSem.Word(n2w 0).
Proof.
intros C Lm Le Fit Run;rewrite creation_branch_shape in Run.
destruct(Yejm _ _ _ _ _ s6 s7 Run)as(b1&ls1&rt1&v1&u1&last&En1&Ev1&Inner& ->).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in*.
destruct(Yejm _ _ _ _ _ en last Inner)as(b2&ls2&rt2&v2&u2&last2&En2&Ev2&Tail& ->).
assert(Cen:code en=Yi)by(unfold en;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Ev1);exact C).
destruct(YejW en u2 _ b2 ls2 rt2 v2 Cen En2 Ev2)as(p&nb&_&_& -> &_).
set(en2:=set_var(strlit "ct")(ValWord p)(set_locals(locals en)u2))in*.
destruct(Ya5 _ _ _ _ Tail)as(y1&Ec&Es).
destruct(YbP _ _ _ _ _ Ec Logic.I)as(vs3&b3&ls3&rt3&v3&z3&_&_&_&_&Ey1).
assert(Lct:Ya y1(strlit "ct")p)by(subst y1;unfold Ya,en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lmy:Ya y1(strlit "m")mv)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Yhx by discriminate;unfold en;cbn[set_locals locals];rewrite Yhx by discriminate;exact Lm).
assert(Ley:Ya y1(strlit "empty")ev)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite Yhx by discriminate;unfold en;cbn[set_locals locals];rewrite Yhx by discriminate;exact Le).
clearbody en en2;clear Ey1 Tail Ec.
change(Yl last2 mv 96=panSem.Word(n2w 0)).
change(m_chain Yejg)with(Seq(Y77 32(Var Local(strlit "ct")))(Seq(Y77 88(Var Local(strlit "empty")))(Seq(Y77 96(panLang.Const(n2w 0)))(m_chain(List.skipn 3 Yejg)))))in Es.
destruct(Ya5 _ _ _ _ Es)as(x1&R1&T1);destruct(Ya5 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya5 _ _ _ _ T2)as(x3&R3&T3).
unfold Ya in Lct,Ley,Lmy.
destruct(Yeje y1 x1 32 _ mv R1 Lmy ltac:(intros v E;cbn[eval]in E;rewrite Lct in E;injection E as<-;eauto))as(w1&_&_&_&_&L1&_).
destruct(Yeje x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;rewrite L1,Ley in E;injection E as<-;eauto))as(w2&_&_&_&_&L2&_).
destruct(Yeje x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w3&E3&_&P3&_&L3&_).
cbn[eval]in E3;injection E3 as<-.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yejg) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v _ Ev;cbn[Yejg List.skipn List.In]in In.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(YgT s _ v Ev)|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yejh _ x3 last2 mv T3 ltac:(rewrite L3,L2,L1;exact Lmy)Wd)as(K&_).
unfold Yl;rewrite K,P3;[reflexivity|].
intros o e In E;cbn[Yejg List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia.
Qed.
Definition Ymr2 {F}(s:state 64 F)mv(dlen:word 64):=Yl s mv 96=panSem.Word(n2w 0) \/Yl s mv 96=panSem.Word dlen.
Theorem Ymr3 {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yn m h0 ->w2n h0<=w2n Yy ->YlW bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YCT s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab -> (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YNz 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) -> (forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejo m h0 bo arr pl rows n bs cells u(clock site)) -> (exists st pad,Yb5 s5 st pad YG) ->forall tx dlen,Ya s5(strlit "tx")tx ->w2n tx+208<=w2n mv ->Yl s5 tx 200=panSem.Word dlen ->caller_path Yol YcT site YPF s5 ->Ya site(strlit "m")mv/\Ymr2 site mv dlen.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)tx dlen Tx5 TxLow Len5 R.
pose proof(YejK m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(YejW s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yn in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yac hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yn s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite Yhx by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YKz;apply(YeeW bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yejd k In)). }
assert(Ti6:YCT s6(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yn in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(YmB _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YNz 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb5 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
  destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(Yejr s6(YNz 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Cell7:Ymr2 s7 mv dlen).
{ destruct(bool_decide(r=n2w 0));cbn[negb]in E7.
- change(evaluate(YRs,s6)=(None,s7))in E7.
left;exact(Ymr1 s6 s7 mv hp5(proj1 M6)Lm6 Le6 ltac:(pose proof(w2n_lt tab);lia)E7).
- change(evaluate(YejZ,s6)=(None,s7))in E7;right.
refine(Ymr0 s6 s7 mv tx hp5 dlen Lm6 Le6 _ TxLow ltac:(pose proof(w2n_lt tab);lia)_ E7).
+unfold Ya;rewrite Lc6 by discriminate;exact Tx5.
+unfold Yl;rewrite Mem6;exact Len5. }
assert(Post:(r=n2w 0 ->Yl s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl s7 mv field=Yl s6 mv field) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\ FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\ FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\ (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\ exists H7 kv,Yn s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yy/\ memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\ (r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YRs,s6)=(None,s7))in E7.
assert(A6:reached YPF s5 YejX s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YPF s5 YejY s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YPF s5 YRs s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(Yejq m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh Hs6 ltac:(exact(YmB _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(YejZ,s6)=(None,s7))in E7.
destruct(Yejl m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yn;rewrite G7;exact Hs6|split;[exact(YmB _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YCT s7(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yn in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
  destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Yeje s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yzc in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YCT s8(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yn in*;rewrite G8;exact Hs'|unfold Yn in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yzc by lia;lia]).
assert(Hh8:Yn s8 H7)by(unfold Yn;rewrite G8;exact Hh7).
  destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yn in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(Yh1 s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yejc s8 _(mv+n2w 32)%w kv);[exact(Ybj s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yn s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yy/\Y2z s8 hp tab 20 24 a/\ forall b len,owns b len ->YoY b len tab(array_keys a)(array_nodes a)(array_order a)(Yde a)24/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YoY,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,YcI kv 20 c ->exists b len,owns b len/\YD b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y1X(n2w 88)tab kv 20 YejN At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y1X tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yy)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(YejU s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yn in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
pose proof(YI _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hh8 in Q;injection Q as<-.
apply YKz;apply(YefM m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YD;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(YeeV bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
  destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Yeje s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9 ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yzc in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Yeje s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yzc in A by lia;lia. }
pose proof(Yejs _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
split;[unfold Ya;rewrite L11,L10,L9,L8;exact Lm7|].
unfold Ymr2,Yl in*;assert(Off:w2n(mv+n2w 96)%w=w2n mv+96)by(apply Yzc;pose proof(w2n_lt tab);lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by(pose proof(w2n_lt tab);lia);lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 96)%w(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);exact Cell7.
Qed.
Theorem Ymr4 {F}(a:state 64 F)mv bo arr pl rows n bs cells site:mapped a ->Yn a mv ->w2n mv<=w2n Yy ->YlW bo arr pl rows n bs cells a ->(exists c,cells c) -> (forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) -> (exists st pad,Yb5 a st pad YG) -> (exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) -> (exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) -> (forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab -> (exists base,FLOOKUP(globals s1)YFI=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\ (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YD lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YNz 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) -> (forall u,reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->Yejo a mv bo arr pl rows n bs cells u(clock site)) ->forall tx dlen,Ya a(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+208<=w2n mv ->Yl a tx 200=panSem.Word dlen ->caller_path Yol YcT site YkG a ->Ya site(strlit "m")mv/\Ymr2 site mv dlen.
Proof.
intros Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA tx dlen Txa TxLo TxHi Len R.
pose proof(YejK a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YKz;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached YkG a(DecCall(strlit "m")One(strlit "msg_new")[]Y3I)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached YkG a Y3I(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:YeeC(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(YeeY a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YI _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yac mv(n2w 176))).
{ pose proof(Yejv mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yac mv(n2w 176))in*.
pose proof(YF8 bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YKz;apply(YeeW bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(Yejx Yejw Yvg YkG a sm site mv Path Qm Msm Lmm ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YF8 bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yn sn tab)by(unfold Yn;rewrite Gsn;exact Hmid).
pose proof(YF8 bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yn in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(Yejy a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(YmB _ _))ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yn in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Yhx by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached YkG a YNE s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(YejO a mv bo arr pl rows n bs cells s1 tab stop site YkG a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia) (YmB _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(YejT a mv bo arr pl rows n bs cells s3 tab site YkG a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
change(w2n YG)with 2701132496 in TxLo,G80.
assert(Off:w2n(tx+n2w 200)%w=w2n tx+200)by(apply Yzc;pose proof(w2n_lt mv);lia).
refine(Ymr3 a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(YmB _ _)Atk Ti5 Gk Hp5 M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab _ _ _ tx dlen _ TxHi _ R5).
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YD;change(w2n lo)with 88;lia.
+intros u AtU Mem Send;apply(GA u(reached_trans _ _ _ _ _ _ Q5 AtU)).
*rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
*intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YD;change(w2n lo)with 88;lia)), (Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2).
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yaf _ _ Cs YkG a YPF s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yaf _ _ Cp YkG a YPF s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
+unfold Ya;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;rewrite La_s1 by discriminate;exact Txa.
+unfold Yl in*;rewrite(Mc5(tx+n2w 200)%w ltac:(lia)ltac:(lia)),(Mc3(tx+n2w 200)%w ltac:(unfold YD;change(w2n lo)with 88;lia)), (Low1(tx+n2w 200)%w ltac:(lia)),(Ksn(tx+n2w 200)%w ltac:(lia));exact(eq_trans(Low(tx+n2w 200)%w ltac:(lia))Len).
Qed.
End QetD.
Module QetE.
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
Import QN QT QY.
Open Scope N_scope.
Import QeM QHB Qiv QU QaM Qak Qa5 QJ QBe.
Local Opaque evaluate Yi.
Import QaZ QaB Q6N Qfj Q3N Qaa QQ Qaj Qbb QWx Qdpj Q0P Q1G QZ Qo0 Q6Q.
Import QS2.
Import QJQ Qav Qbs Qa7W Qmv.
Local Definition Ymr5(p:prog 64):=match p with Dec x _ _ _=>bool_decide(x=QWx.access_key)|_=>false end.
Local Definition any_call(f:funname):=existsb(fun g=>bool_decide(f=strlit g))["count_tokens_in_data";"u256_is_zero";"memeq"].
Local Definition Ymr6:prog 64:=match Yanz with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Local Definition Ymr7:exp 64:=match Yanz with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Local Example body_shape:Yanz=Dec(strlit "data")One Ymr7(Dec nkey One(YxT 200)Ymr6).
Proof. vm_compute;reflexivity. Qed.
Local Example tail_marked:Ymr5 YbAO=true/\Ymr5 Yanz=false/\ Ymr5(Dec nkey One(YxT 200)Ymr6)=false/\local_path_check nkey any_call Ymr6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example fees_closed:forallb(YaD Ymr5 any_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ymr6 YbAO Yanz Ymr7.
Lemma Ymr8 {F}(s a:state 64 F)tx n:code s=Yi ->Ya s(strlit "tx")tx ->reached Yanz s YbAO a ->Ya a nkey n ->Yl s tx 200=panSem.Word n.
Proof.
intros C Tx R Nn;destruct tail_marked as(Mt&Mb&Mn&Check).
destruct(Ya3 _ _ _ _ R)as[(E&_)|(q&u&Edge&Rest)];[rewrite E in Mb;congruence|].
rewrite body_shape in Edge;inversion Edge;subst.
destruct(Ya3 _ _ _ _ Rest)as[(E&_)|(q&w&Edge2&Rest2)];[rewrite E in Mn;congruence|].
inversion Edge2;subst.
pose proof(YblA Ymr5 any_call nkey Ymr6(set_var nkey val0(set_var(strlit "data")val s))fees_closed C Check _ _ Rest2 Mt)as Same.
lazymatch goal with H:eval _(YxT 200)=Some _|- _=>rename H into Ev2 end.
unfold Ya in Nn;rewrite Same in Nn;cbn[set_var set_locals locals]in Nn;rewrite FLOOKUP_UPDATE in Nn.
destruct(decide _)as[_|Bad]in Nn;[|contradiction Bad;reflexivity];injection Nn as ->.
rewrite(YbA9 _ s)in Ev2;[exact(YbDA s tx 200 n Tx Ev2)| |reflexivity|reflexivity].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Transparent Ymr6 YbAO Yanz Ymr7.
Theorem Ymr9 {F} (s t:state 64 F)ret:forall tx,Ya s(strlit "tx")tx ->mapped s ->evaluate(Yanz,s)=(Some(panSem.Return ret),t) ->exists ws n r v,Yl s tx 200=panSem.Word n/\YbAu s ws/\ (eval s(YxT 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ w2n n<=Yko 1/\r<=12000/\ ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YbAp ws)*16+(12000+r)))].
Proof.
intros tx Tx M E;destruct(YbBN _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yhh _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
destruct(YbAx a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAy _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAu a widths/\ (eval a(YxT 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge YbAj(n2w(YbAp widths))).
{ destruct(classical_dec(eval a(YxT 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(Ylar a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaG YbA4 YbA6 charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaN.Ybg nkey YbA4 eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaN.Ybg recipient YbA4 eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid YbAj(n2w(YbAp ws)))by(unfold Ya;rewrite(QaN.Ybg YbAj YbA4 eq_refl _ _ _ B Logic.I);exact Tok).
destruct(Ylaq mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).
assert(Fa:forall off,eval a(YxT off)=eval s(YxT off))by(apply YbA9;[exact TxA|exact Ma|exact(YbH _ _ _ _ R)]).
exists ws,n,(w2n r),v;split;[exact(Ymr8 s a tx n(proj1 M)Tx R Nn)|].
split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAu in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
Definition YmrA {F}(s:state 64 F)tx:=exists p count widths,Yl s tx 208=panSem.Word p/\Yl s tx 216=panSem.Word count/\list.LENGTH widths=w2n count/\slots widths<=92274688/\ stored_widths(memory s)p 0 widths.
Definition YmrB {F}(s:state 64 F)tx:=exists n,Yl s tx 200=panSem.Word n/\w2n n<=262144.
Theorem YmrC {F} (s t:state 64 F)tx ret:Ya s(strlit "tx")tx ->mapped s ->evaluate(Yao8,s)=(Some(panSem.Return ret),t) ->YmrA s tx ->YmrB s tx.
Proof.
intros Tx M Run Listed;pose proof(proj1 M)as C.
destruct(YaMi _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Yanz,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YbA8 s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(Ymr9 child z val tx Local M Calc)as(ws&n&r&v&Cell&Receipt&Legacy&Data&Rec& ->).
exists n;split;[exact Cell|].
pose proof(YbB1 _ _ Receipt)as Rows.
assert(Keys:slots ws<=92274688).
{ destruct Receipt as[(-> &_)|(q&m&Q&NumM&Cells)];[vm_compute;discriminate|].
destruct Listed as(p&count&widths&Base&Num&Len&Keys&Stored).
pose proof(YbDA _ _ _ _ Local Q)as Bq.
pose proof(YbDA _ _ _ _ Local NumM)as Bm.
change(Yl s tx 208=panSem.Word q)in Bq;change(Yl s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
assert(Same:widths=ws)by(eapply YbCS;[exact Cells|exact Stored|exact Len|intros;reflexivity]).
subst ws;exact Keys. }
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply Yvs in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMh in Val;injection Val as _<-.
change(Yko 1)with 31104957929 in Data;change(Yko 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec.
change(w2n(n2w((4*w2n n+YbAp ws)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YbAp in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
Import QG QJ QQ Qnx QN QT Qac QY QU Qak QWQ QcA Q93 QS2 QaM QFu QkC Qae Qaj ProtectedGlobal Qdpm Qdpn Qaa QaXe Q1G.
Local Abbreviation price:= (YfK "price").
Local Abbreviation charge:=(YfK "intrinsic").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Theorem YmrD {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydv false)m ->caller_path price Ygv p(Ydv false)m ->Ya p(strlit "tx")tx ->YmrA p tx ->YmrB p tx.
Proof.
intros M R Path Name Listed.
destruct Ylaw as(First&Slots&Read).
destruct(YxQ charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfS _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact YaeQ).
pose proof(YgH _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold YmrA,YmrB,Yl in*;rewrite Mem in*.
assert(No:price Yaet=false)by reflexivity.
unfold Yaet in No,Tail.
destruct(YSE _ _ _ _ _ _ _ _ _ No Tail)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some([(tx_key,One);(Y4q,One)],(Yao8,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)D L)as ->.
pose proof(YbA8 s _ _ _ _ _ _ _ Args D(proj1 Ms)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(YmrC child z tx v Local Ms Calc Listed).
Qed.
Lemma YmrE {F}(p en:state 64 F)tx hp:Ycq8 en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->YmrA p tx/\(forall i,i<=216 ->Yl p tx i=Yl en tx i).
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yl p tx i=Yl en tx i).
{ intros i B;unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|exact Header].
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact K|]]]].
apply(YbCl(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End QetE.
Module QetF.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ Qae QaT Qat Qaz Qas Qab QU QaQ.
Import panLang.
Import Qaw QT QaI.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG.
Import QaA QcGP QoN QQG QcGB QbL QS2 QET Qr5 QWQ QG QJ QN QT QU QQ Qaw Qah Qai QaI Qak QbY Qc4 Qae Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ Qae.
Import QET Qak Qnx Qc4 QaA Qai QbL QcGW QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(YfK "price")Yfk(Ydv false)=Some Ygv/\ spine_slot Yfk(strlit "tx")(Ydv false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import QcGM QetE QaXe.
Lemma YmrF {F}(s:state 64 F)tx hp:Ycq8 s tx ->Yn s hp ->w2n tx+208<=w2n hp.
Proof.
intros(a&n&widths&_&_&_&_&_& (h&fp&sp&Ph&_&Above&_) &_)H.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-;lia.
Qed.
Theorem YmrG input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->exists decoded ts,Ya en(strlit "tx")decoded/\Yn en ts/\w2n decoded+208<=w2n ts/\Ycq8 en decoded/\YmrB en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
exists decoded,hp;split;[exact Named|split;[exact(proj1 Ap)|]].
destruct(YhmI start en lower decoded M At Te Input Named)as(_&Pre&_);split;[exact(YmrF _ _ _ Pre(proj1 Ap))|split;[exact Pre|]].
assert(TpName:Ya p(strlit "tx")decoded).
{ destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_&Em).
unfold Ya;rewrite(Yzk _ _ _ _ _(strlit "tx")Head eq_refl),Em;exact Named. }
destruct(YmrE p en decoded hp Pre(proj1 Ap))as(Listed&Header).
{ intros a Lo Hi;apply PriceWords;[change(2701132496<=w2n bs)in Sponge;lia|right;lia|exact Hi]. }
destruct(YmrD start m p decoded M Rm Head TpName Listed)as(n1&Cell&Small).
exists n1;split;[rewrite<-Header by lia;exact Cell|exact Small].
Qed.
End QetF.
Module QetG.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas Qaa QZ Qab QU Qad Qac Qc7 QaQ.
Import panLang.
Import Qaw QT QaI.
Import Q7C QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QXX QS2 Qb34 QcFS QvP QET Qyp Qyo Qb8 Qlf QSD Qmv Qb2n Qb2o Qb2e Qb3P Qb3E QcFT Qb3d QcFW QdO Qan QaT Qat Qaz Qaa Qc7 QaQ.
Import Qr5 QWQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaI Qak QbY Qc4 Qcb QZ Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import Qb3E QcFa QSD Qas Qcb Qan Qae QG QJ Qa5 QY QaI Qai QU QN QT QQ Qah Qac QKG Qmv Qb3d Qad QZ QcFs QcFt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas Qaa QZ Qab QU Qad Qac Qc7 QaQ.
Import panLang.
Import Qaw QT QaI.
Import Q7C QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QXX QS2 Qb34 QcFS QvP QET Qyp Qyo Qb8 Qlf QSD Qmv Qb2n Qb2o Qb2e Qb3P Qb3E QcFT Qb3d QcFW QdO Qan QaT Qat Qaz Qaa Qc7 QaQ.
Import Qr5 QWQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaI Qak QbY Qc4 Qcb QZ Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import Qb3E QcFa QSD Qas Qan Qae QG QJ Qa5 QY QaI Qai QU QN QT QQ Qah Qac QKG Qmv Qb3d Qad QZ QcFs QcFt Qh5 Qcb.
Import words.
Import asm.
Import QT QN QJ QbY Qac QQ Qai Qdc Qaa Qak QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QET Qnx Qc4 Qa5 QaM Qak.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak QbY QaX QPM QY QaP Qab QaI Qai Qlf QvP Qh5 Qcb QoN QcFa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qaz Qas Qaa QZ Qab QU Qad Qac Qc7 QaQ.
Import panLang.
Import Qaw QT QaI.
Import Q7C QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC QET Qh5 QqO QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QXX QS2 Qb34 QcFS QvP QET Qyp Qyo Qb8 Qlf QSD Qmv Qb2n Qb2o Qb2e Qb3P Qb3E QcFT Qb3d QcFW QdO Qan QaT Qat Qaz Qaa Qc7 QaQ.
Import Qr5 QWQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qai QaI Qak QbY Qc4 Qcb QZ Qae Qad Qab Qnx Qh5 Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qnx QET.
Import Qb3E QcFa QSD Qas Qan Qae QG QJ Qa5 QY QaI Qai QU QN QT QQ Qah Qac QKG Qmv Qb3d Qad QZ QcFs QcFt Qh5 Qcb.
Import words.
Import asm.
Import QT QN QJ QbY Qac QQ Qai Qdc Qaa Qak QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QET Qnx Qc4 Qa5 QaM Qak.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ QaX QPM QY QaP Qab QaI QvP Qh5 QcGX Qs9 Qmv Qlf.
Import Qak Qnx Qcb Qc4 Qai QcFa.
Import QoN QQG QbY QcGk QcGm QcGl QXX Qb3r QcGn QcGt QcFW QcH2.
Import Qb2f Qb2x Qb3d Qb2z Qb2o Q7C QWQ QetD.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition YmrH {F}(e:state 64 F):=exists tx ts n,Ya e(strlit "tx")tx/\Yn e ts/\ w2n YG<=w2n tx/\w2n tx+208<=w2n ts/\Yl e tx 200=panSem.Word n/\w2n n<=262144.
  Definition YmrI {F}(s:state 64 F):=exists msg,Ya s(strlit "m")msg/\ exists n,Yl s msg 96=panSem.Word n/\w2n n<=262144.
Theorem YaWV input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall pre m site,reached QG.entry_call start Yae pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\Yql pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yol YcT site(Ydv false)m ->lower<=clock site ->inv m ->YeYl bo arr pl rows n bs cells m -> (forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->YmrH e) ->YmrI site.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YxD input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Ymg input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Data.
assert(Mid:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeiz start pre m lower bs pl rows n bo arr c M(Yaa _ _ _ D)U P ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->caller_path YmK YkG a YeH e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yeki u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(YhlL input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(YemE start e a u bs pl rows n bo arr tx log buf key mv _ M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(Yelz u tx key _ Hit)]. }
assert(InvE:forall e,caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhlK input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
destruct(YxQ YmK Yol _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YxQ Yfk YmK _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yas _ _ _ _ Ras)as Ta;pose proof(Yas _ _ _ _ Rea)as Te.
pose proof(InvE e ToE ltac:(lia))as Ie.
assert(Fl:YekQ e bs(w2n YG)).
{ pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhkf e bs pl rows n bo arr c Cat row tab Member RowSlot);lia. }
assert(Bs:w2n bs<=w2n bo)by lia.
pose proof(Yaa _ _ _ D)as B.
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(YekW start e a bo arr pl rows n bs cells M B Cells AtE EtoA Sponge Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&OrdA).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeYd start m lower M B U P Mid ltac:(pose proof(Yas _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm pre m e a mv At Initial Fresh ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit)as(((nk&Nk&Bound) &RowsA) &Recipient).
assert(NkVal:w2n(n2w nk:word 64)=nk)by(rewrite w2n_n2w;apply N.mod_small;change(nk<18446744073709551616);lia).
destruct(Yek9 m a h mv(n2w nk)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Yby5 start e YeH M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
destruct(Data e ToE ltac:(lia))as(tx&ts&dlen&NameE&Hts&FloorTx&RoomTx&Cell&Small).
unfold Yn in Hts,He;rewrite He in Hts;injection Hts as<-.
pose proof(OrdA eh He)as Oh.
assert(TxA:Ya a(strlit "tx")tx)by(unfold Ya;rewrite(Yzk _ _ _ _ _(strlit "tx")EtoA eq_refl);exact NameE).
assert(CellA:Yl a tx 200=panSem.Word dlen).
{ unfold Yl in*;rewrite(YelG e a eh _ _(tx+n2w 200)%w Me He Le(YekV start e M B AtE)EtoA);[exact Cell| |];rewrite Yq by(pose proof(w2n_lt eh);lia);lia. }
destruct(Ymr4 a mv bo arr pl rows n bs cells site Ma Ha Limit Ia Cells Sp ltac:(exists YcZ,YcY;exact Lay)KS KK)with(tx:=tx)(dlen:=dlen)as(Named&Short).
- intros sn s1 tab Q Cr Hp.
destruct(YelA start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L0&R0).
split;[exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L0;lia|exact R0]]|].
split;[exact(RowsA sn s1 tab Q Cr Hp)|].
exact(Yemr start e a sn s1 mv tab M B AtE EtoA Ha Limit OrdA Recipient Q Cr Hp).
- intros u R Send MemKeep.
destruct(Hits e a u mv ToE ltac:(lia)EtoA Ha OrdA R Send MemKeep)as(key&Name1&Pair).
exact(Yeko a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name1(Pair _)).
- exact TxA.
- exact FloorTx.
- lia.
- exact CellA.
- exact After.
- exists mv;split;[exact Named|destruct Short as[Z|Z]].
+exists(n2w 0);split;[exact Z|change(0<=262144);lia].
+exists dlen;split;[exact Z|exact Small].
Qed.
Theorem YmrJ input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=YlW bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yae pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Yfk YeH e(Ydv false)mid ->lower<=clock e ->caller_path YmK YkG a YeH e ->caller_path YmK YkG a(Ydv false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YW4 e) ->forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc ->forall entered fresh,reached QG.entry_call start Yae entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path Yol YcT sc(Ydv false)fresh ->YmrI sc.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
intros en mid Ren Fresh Path.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YewM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YV6 start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
apply(YaWV input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->YgP first bo arr pl rows n bs ws u ->YgP first bo arr pl rows n bs ws v)by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
assert(Inp:forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(proj1(Spans iter T R))).
destruct(QetF.YmrG input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(tx&hp&Nm&Hen&Room&_& (dlen&Cell&Small)).
destruct(Qdpq.Ylb0 input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_&_&_&_&tx1&hp1&Nm1&NmE&Hen1&Ts&Keep& ((LocE&_) &_) &Lo&_).
unfold Ya in Nm,Nm1;rewrite Nm in Nm1;injection Nm1 as<-.
unfold Yn in Hen,Hen1;rewrite Hen in Hen1;injection Hen1 as<-.
assert(Rm:reached QG.entry_call start(Ydv false)mid)by(eapply reached_child;[exact Ren|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ PathE))as AtE.
destruct(Yhnp input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)as(_& (tx2&r2&eh&Nm2&_&_&He&Hr&_) &_).
unfold Ya in NmE,Nm2;rewrite NmE in Nm2;injection Nm2 as<-.
exists tx,eh,dlen;split;[exact NmE|split;[exact He|split;[exact Lo|split;[exact(QetF.YmrF _ _ _ LocE He)|split;[|exact Small]]]]].
unfold Yl in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QetG.
Module QetH.
  Import Qc3z.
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
Import QT Qag Qan QaI QQ Qac QJ QY QN Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaI Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd QdK Qe8 Qh5 QqO QXX QUX QoN QIu QT6 QkP Qqw QTd QxA QJc QuY QGz QcIC Q2h QcID Q9n QH7 QcII QMn QcD6 QbYN QcCt Qa5 QcIP QkV.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Import QaM Qnx QetG.
Theorem YmrK input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->forall sc,reached QG.entry_call start YcT sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yae entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path Yol YcT sc(Ydv false)fresh ->YmrI sc.
Proof.
intros Eligible D start U P Res sc Site Time entered fresh Renter Fresh0 Path0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yhql input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yeiu input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yeix input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9u input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhnw input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YewP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:YgP b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPv b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YYp start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaf _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")YdE YpB=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjF,b)=(None,bret) ->lower+1<=clock bret -> (YgP b bo arr pl rows n bs ws b/\YkX b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws bret/\YkX bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaM b YjF b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y6I input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower+1<=clock hret -> (YgP b bo arr pl rows n bs ws h/\YkX h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws hret/\YkX hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yja h Ygk h).
{ change(reached(Seq Ygk Yhd)h Ygk h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y6I input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->lower+1<=clock init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhr1 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yewe b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo)by(intros init R;pose proof(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhqm start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YeT start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yae x ->lower+1<=clock x ->YgP b bo arr pl rows n bs ws x/\YkX x bs bo).
{ intros x Rx Tx.
exact(Yewd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->YgP b bo arr pl rows n bs ws u ->YgP b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yewl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yae pre ->lower+1+1<=clock pre ->YlW bo arr pl rows n bs(fun c=>c=ws)pre ->YkX pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhqq input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YmrJ input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time entered fresh Renter Fresh0 Path0).
Qed.
Theorem YmrL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->forall sc,reached QG.entry_call start YcT sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yae entered ->evaluate(Qc4.fresh_tx_call,entered)=(None,fresh) ->caller_path Yol YcT sc(Ydv false)fresh ->YmrI sc.
Proof.
intros D start U P Res.
refine(YmrK input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QetH.
Module QetI.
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
Import QZ QT Qag QcS Qca Qea Qj5 Qil QiK QaG Qah QnN QmD Qn2 QQ QbF QaH Qac Qai QmV QjF QdI Qna QiX Qaf QeW QJ Qab Qck QY QN QG Qj9 Qng Qip QiH QhQ QcTR QcTQ QbC7 QbCE QbX1.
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
Import QCi Qxd QbfG QDs QbfI Qas QT Qag Qca Qil Qap QiK QaG Qah QQ Qac QdF QjF QdI Qaf Qaq QJ Qaj Qfb Qsv QoQ Q0S QY QN QG Qj9 QkF QiM Qat QMm QcaU QaU QcK.
Import byte.
Import QE4 Qaj Qll QDe QpG Qqv QaU QpI Qdx Qbf QdF QdI QkF QiM Qat QGm QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas QcS Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QZ QT QHw QC1 QHr QJj Qap Qbk QaG Qah QQ Qac Qw7 Qai QJ Qab Qzi QY QN QG Qae Qbb Qad QD3 QFj QJd QH8 Qag Qca QcK Qxd QCp Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QiX QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdI Qaf QN QAM Qa2i QdbW Qj9 QjF Qaci Qbf Qaj QhQ QYy QZy QhA Q6w Q4C Qas QUS Q0q Qgk QcK QXH Qag Qaq QGS QJ QVV QJm Qx9 QSb Qck QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qbk QaG Qah QQ QaH Qgk QAi Qac Qai QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby Qbb QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w QdI Q0G Qap.
Import alignment.
Import Qcvf Q4D QSb Qad Qx9 QOt Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 Qaf Qj9 QdF QcwC Qcvg QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QcU1 QLN QSR Qa2 Qlp.
Import Qat QYX Qcwp Qcwq Qcwr QcxO QcvR QT8 QcwD QaX QaU QZg QmH Qhv QkV.
Import ffi.
Import List.
Import QcIQ Qas QaX QdI Qab Qck QcIe QcIg QiX QGm Qat QcIp Qbb Qbk Qbf Qdx QZJ Qap Qea QZ Qag Qaf Qac QQ QG QN QT QaG Qah QY Qai QbF QaH Qgk QeW QyN QJ Qaq Qad7 Qaj QfF Qae.
Import Parameters SourceSemantics.
Import QkV QT8 QZg Qcxl Qcxj Qhv QJm QcIQ QcIp Qcyl Qcyn QZ QT Qea Qap Qai QdI Qna Qaf QJ Qab Qck QN QG Qip QiH Qil QiK QeW QQ Qah Qac Qaq Qj9 QiX QmD QjF QcS.
Import Base.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QdF Qaf Qaq QJ QY QN QG QZ Qap QaG QdI QjF QcK QcS Qaj.
Import Parameters.
Import extra.
Import Qab Qbk QiH Q17 Q3W Q0u QcK QY QyN QHK Qag QaG Qa7 QcS Qcyq QcIp QeW QkV Qcyn Qcyr QcJ QzJ QTO Qhv QczO.
Import panLang.
Import Qj9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qca QiB Q3h QZ QT Qea Qap Qai QdI Qna Qaf QJ Qab Qck QN QG Qip QiH Qil QiK QeW QQ Qah Qac Qaq Qj9 QiX QmD QjF QcS.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai QdF Qaf Qaq QJ QY QN QG QZ Qap QaG QdI QjF QcK QcS Qaj.
Import Parameters.
Import extra.
Import Qbk QeW Q17 Q3W Q0u QcK QyN QHK Qa7.
Import QdF QbES QbBM QbBJ QBR Qea QiH Qq3 Qip QbBL Qai Qck QcS Qab QbF.
Import Qil SiteTracker.
Import Q3h Q0S QiK QjF QaG QQ QaU Qdx Qaj QdI QG QJ Qaf QN QT Qaq QY QVF Qap Qag QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qag Qap QG QJ Qaq Qaf QN QT QY Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF Qip QiK QGm Qat Qas QcJ QcbH Q0T QcaV Q0S Qj9 Qca Qby Qae Qad Qb5 QcTQ QcTR.
Import HostMemory.
Import alignment.
Import QczQ QY7 QdbX Q3h Q0S QGm QcTR QcTQ Qaci Qbf QMm QcaU QaU Q0T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Theorem YmrM(Reg:T->Prop) (p z x:T)r lower site args: (forall a b,mapped a ->YlR a b ->Reg a ->Reg b) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->lower<=clock z ->YWO Reg p lower(strlit "move_ether") ->YWO Reg p lower(strlit "emit_transfer_log") ->reached prologue p site x ->YJ site(strlit "run_precompile")args ->Reg x.
Proof.
intros Frame Mp Init Run Time Move Emit At Here.
set(Tracked:=Yigo Reg).
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YkgE as(Closed&Prefix).
set(Inv:=fun s:T=>forall v,Yx v=Yx s ->memaddrs v=memaddrs p ->be v=be p ->Tracked v).
assert(End:Inv x).
{ refine(Qaci.reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue p Inv _ _ _ Closed prologue Prefix p site x(proj1 Mp)(reached_root _ _)_ At Mark).
- intros s t Same Prior v Eq Dom Byte;exact(Prior v(eq_trans Eq Same)Dom Byte).
- intros q Pure u o t Now Prior RunQ _ v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
exact(YdJ _(@Yb3 HostMemory.HostMemory 3)q Pure u t o(YN _ _(proj1 Mp)_ _ Now)RunQ).
- intros q f args0 Ok Called u b ls rt o t Now Prior Enter RunQ Flow.
pose proof(path_mapped _ _ _ _ Mp Now)as Mu.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Now Called Enter)as Visit.
destruct(evaluate_invariants _ _ _ _ RunQ)as(Dom1&_&Byte1&_).
pose proof(YbH _ _ _ _ Visit)as Dom0;pose proof(reached_byte_order _ _ _ _ Visit)as Byte0.
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+intros v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
destruct Enter as(vs&Args&Look&Tick);pose proof(proj1 Mu)as Cu;rewrite Cu in Look.
exact(Yb3 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t o Cu RunQ).
+apply bool_decide_spec in M;subst f.
pose proof(YaP _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(Yigq Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Move q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(Yigr Reg t v);[|exact(Yigp Reg t(YI _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
+apply bool_decide_spec in M;subst f.
pose proof(YaP _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(Yigq Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Emit q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(Yigr Reg t v);[|exact(Yigp Reg t(YI _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
- intros v Eq Dom Byte;apply(Yigr Reg p v);[|exact(Yigp Reg p Mp Init)].
split;[exact(f_equal snd Eq)|split;[exact Dom|split;[exact Byte|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]]. }
exact(Yigq Reg Frame x(End x eq_refl(YbH _ _ _ _ At) (reached_byte_order _ _ _ _ At))).
Qed.
  Theorem YmrN input ctxt s0 k cut(x en fin:T)r ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(clock(x)) ->cut+1<=clock x ->2<=clock x ->YjRL start(clock x-1) ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->cut<=clock fin ->Yl en ev 112=Word msg ->~YiP en msg ->Yfue en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low&E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YC QG.entry_call start(low+1))by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YB QG.entry_call start(low+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:Yhrr en msg).
{ refine(YjRK input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YF en ev)by(change(YF(Yj en)ev);rewrite Frame;exact(proj1 Root)).
exact(YjQw input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr(Yhrs input ctxt s0 k en msg D Visit Index)).
Qed.
Theorem YmrO input ctxt s0 k cut x en r fin ev rec(Reg:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin -> (forall m,Yl en ev 112=panSem.Word m ->~YiP en m ->Yfue en) -> (forall s,Reg s ->exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall s t hp top,mapped s ->table_heap_frame s t hp top -> (forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->YWO Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run NoErr TimeFin Raw Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&_).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(YiQP input ctxt s0 k x cut D U P(YiC _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->YxS en cell).
{ intros cell Later.
destruct(classic(YiP en msg))as[Quiet|Busy].
{ destruct(YazM en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Y6f en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Raw msg eq_refl Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:Yhy caller ev(rec+n2w 16)%w).
{ apply(YuF en caller ev _ Fr FreshEn).
intros w Later.
refine(YZn input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YN _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcD caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yihs input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
  Theorem YmrP input ctxt s0 k cut x en r fin ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yih start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->Yl en ev 112=panSem.Word msg ->(~YiP en msg ->Yfue en) ->forall a,w2n ev<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P Setters Auth Time At Evx Curx Site Frame Run NoErr TimeFin Ptr Above a High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(M:mapped start)by exact(conj C0(YQ guestAst _ s0 D)).
destruct(YiQN input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(YiQP input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Slot:memaddrs en(ev+n2w 112)%w).
{ exact(QJd.Yg07 en ev Men Fr 112 ltac:(lia)eq_refl). }
assert(Move:forall w,w2n rec+16<=w2n w ->YxS en w).
{ intros w Hw;destruct(classic(YiP en msg))as[Quiet|Busy].
- intros site caller args b ls rt Ac Call _;exfalso.
exact(Y6f en caller site args ev msg(proj1 Men)Even Slot Ptr(proj2(YazM en fin ev msg r Even Ptr Run NoErr))Quiet Ac Call).
- refine(Above Busy w ltac:(lia)_).
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
assert(Emit:forall site y args,reached prologue en site y ->YJ site(strlit "emit_transfer_log")args ->Yhy y ev(rec+n2w 16)%w).
{ intros site y args Ay Call;apply(YuF en y _ _ Fr FreshEn);intros w Later;rewrite Tag in Later.
refine(YZn input ctxt s0 k en y site w cut D Site _ _ Ay(ex_intro _ args Call)).
- rewrite Run;exact TimeFin.
- intros p u args0 b ls rt r0 z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r0 z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter RunC FlowC;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t RunC FlowC).
- exact(YfRy input ctxt s0 k en site caller args b ls rt ev(rec+n2w 16)%w a D C0 Site Even Fr ltac:(lia)High Emit Ac Call Enter o t RunC FlowC).
Qed.
End QetI.
Module QetJ.
  Import Qg2 QtU Qpy QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX Qdy.
Import Qa5.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR Qdy QcTJ Qac Qa2 Qcy Qb6 Qaw Qa5 QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QcyL QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QetG QetH QUX QZu QWA Qdy.
Theorem YmrQ:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall en site,reached QG.entry_call start Yae en ->reached Yae en YcT site ->1<=clock site ->YmrI site).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_)start en site Top Path Time.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Top))Path eq_refl)as Way.
rewrite Yh8U in Way.
destruct(Y42 _ _ _ _ _ _ Way Yh8V)as(mid&Ev&R).
refine(YmrL input ctxt s0 k 0 D U1 P1 Res site(reached_trans _ _ _ _ _ _ Top Path)_ en mid Top Ev _).
- lia.
- exact(Yh8T YRa Yol _ _ _ _ R Yh8W Yh8Y).
Qed.
End QetJ.
Module QetK.
Import Qg2 QtU QbN QC3 Qpy QcZ QY.
Import QaI Qxu.
Import Qbw QHu QaJ Qap Qac Qan Qai QaT Qah Qaw Qqs Qzg Qd7 Qxd Qb5 Qag Qb3 QUd QaX QaM QQ Qkf Qg6 QqE QbB QJ QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m QTx QU2 QcHN Qab Qdv QaE QbRY Qaj QcHr QQp Qaa QZ QU.
Import panSem.
Import QzZ Qaw Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae QhN Qau Qas QaD Qb3.
Import SourceSemantics.
Import Qai QdZ Qan QY QU Qad.
Import panProps.
Import QGI Qah QkM QPu QVe.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import QfZ QQ0 QblL Qbg4 Qdl QeA Qas QT QU Qan Qah QQ QbF Qai QJ Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN Qau QG QcTn Qag Qbd QaW Qaf QkF QiM Qat Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QcZ Qd7 QaX QZ Qa2 Qa7 Qg6 Qad Qaj Qaa Qbe QQ QbB QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf Qbb Qvl Qaa Qxu Qzg QgG Qb9 QcoO QcoN Qzq Qagy QDM QkS QTd QcoP QzA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
  Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64), (Ybe start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\ (w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n log+YP<=w2n arr+128/\w2n arr+128<=floor) /\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\ w2n msg+176<=w2n packet/\ YEr mid bs tx log msg fence first(Yai base packet stop) /\ YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(YenU s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(Yho7 s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold YbC in*;now rewrite Gl|].
split;[apply(Yho2 s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yl in*;now rewrite Mem|].
split;[apply(YKr s t msg);[unfold Yl;now rewrite Mem|exact Loc]|].
exact(Yg43 s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
  Lemma range_below_output {F}(start en:state 64 F)p:code start=Yi ->YfA YiI Y5Q YwV p=false ->reached QG.entry_call start p en ->Yg0 start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Ypy(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry YiI creation_child_mark before_creation)(functions guestAst)=true/\ YfA YiI creation_child_mark before_creation QG.entry_call=true/\ YfA YiI creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start creation_body en ->Yg0 start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YFz deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 96)%w=memory caller(msg+n2w 96)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yj1M start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YN _ _ C _ _ W)as Cw.
pose proof(Yas _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbeN _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YKb start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yl w msg 24=Word ptr)by(unfold Yl;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj1L w caller msg ptr Cw Mw(Y38 u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:Yqk u msg).
{ apply(Ybed start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y38 u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YN5 w caller Yd9 hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yac hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(YCm key(Reflected key In)w caller Yd9 hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yn in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbH _ _ _ _ At),(YbH _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yl u msg 24=Word(n2w 0)).
{ pose proof(Yj1N w caller msg Cw Mw RegionW Path)as Z;unfold Yl in*;now rewrite<-Mem. }
assert(Zero:Yl caller msg 24=Word(n2w 0)).
{ unfold Yl in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(YenC u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yak caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yen caller bs tx msg fence first(Yai base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(YdUo start w C W)as(d&Init&From).
pose proof(YN _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ(reached_trans _ _ _ _ _ _ From Branch))), <-(proj2(Yaf _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiRq input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(reached_trans _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 96)%w=w2n msg+96)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Yg0 start deploy x).
{ destruct(range_below_output start w Ybk C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(Yho6 u caller(locals u)target bs tx msg fence first hp stop base(YN _ _ C _ _ At) (Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(YenT u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhoA u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhoB u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg43 u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj1R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 96)%w)x mid val hp stop D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YD;lia]) (conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(Yhnx caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia) (YgR caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
  Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\ QJ.entry_call b(strlit "account_deployable")YFz deploy ls rt/\ evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yx v=Yx mid.
Proof.
intros Map Site Msg;destruct(YeX _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call v)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qca.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YFz p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 96)%w=memory s(m+n2w 96)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Ypy(strlit "process_message"))YfG s creation_body en ->lower<=clock s ->memory s(m+n2w 96)%w=memory en(m+n2w 96)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qca.entry_body s _ _ _ _ _(YN _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybef start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbeN _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbH _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YN _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data) (eq_trans(YbH _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop& (Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 96)%w=w2n m+96)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj1T input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 96)%w)en s packet stop D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YD;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QetK.
Module QetL.
Import Qaa Q3v.
Import Qg2 QtU Qbb QeT QbN Qg6 QHu QC3 Qpy QcZ QY.
Import Qxu Qbw QG5 Qac.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM QcZ Qd7 QaX QZ Qa2 Qa7 Qg6 Qbe QQ QbB QbX QqE Qkf Qbb Q3v Qaa Qxu QcoG.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY Qxu QAR QG5 Qbw Qd7 QcTJ Qac Qa2 QbB Qa5 QU QIT QeW QcoQ QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QAj QcyL Qxu QcoG Qg6 QaX.
Local Opaque evaluate Yi guestAst.
Import QGP QdxT QetK.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yae sys).
Hypothesis Sources:Ybef start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->Y1a s ptr.
Proof. intros T R N;exact(proj1(Yj1C start s ptr lower Map Sources(fun z=>Warm z ptr)T(YPj _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yae sys YhO wrapper) (NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Yl s msg 96=Yl wrapper base 96.
Lemma route_low s ptr:lower<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlmF _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")msg ->Y1a s msg/\low s msg) ->reached Yae sys(Ysd(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_no])YhO entry(Ysd(strlit "process_message"))last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(YV7 entry u p C Prefix)as(Slot& ->);apply YbSl in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Yqk entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d entry u _ msg C Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Yl in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last -> (forall s m,clock last<=clock s ->reached Yae sys YhO s ->Ya s(strlit "msg")m ->Y1a s m) ->reached Yae sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yae sys YhO en/\Ya en(strlit "msg")msg/\Yl last msg 96=Yl en msg 96.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YPj _ _ Top _ _ At0)as At.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO en creation_call last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 en u p(YN _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by(exact(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Prefix))).
rewrite(proj2 Ysu)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Ysu)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YN _ _(proj1 Map)_ _ Inside)|rewrite(YbH _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YL5 c)in Bind.
change(child_run YL5 c creation_call z)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ b c YbWY(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YL5 in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:Yqk en msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d en b _ msg(YN _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yl;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yae sys YfG s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yae sys creation_body en/\Ya en(strlit "msg")msg/\Yl s msg 96=Yl en msg 96.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Yl1L start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YPj _ _ Top _ _ R0)as R.
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YN _ _(proj1 Map)_ _ R)|rewrite(YbH _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(YnB _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtS _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj1Z _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yl;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yae sys Ycq s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Yl1M start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yl en msg 96=Yl v msg 96)by(unfold Yl;now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Yl in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QetL.
Module QetM.
  Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QG Qak QQ QgW QaX Qa5.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qaw QZ QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qd7 QfF Qgk Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import Qxu Qzr QiB Qa2 Qa7 Qg6 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qat Qby QN QT QJ QU QG QQ QaX QaT Qaw Qab QbX QtT Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ QU QG QQ QaT Qaw Qab QaI QNI Qb1F QlT Qxd Qg6 Qd7 QaX Qa5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QU QiB QbX QaM Qa5 Qd7 QaI QaH.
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
Import QG QQ.
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QiB QaH.
Import QbX.
Import Qg6.
Import Qby QN QT QJ Qaf QU QG QQ QaX Qa5 QaT Qaw QZ QaI Qab Qat QtT Qd7 QfF Qgk Qas.
Import ffi.
Import QaX QaT Qaw QZ.
Import Qab Qat.
Import QKL QNI.
Import QQ Qas.
Import QaH Qak QiB QbX QaM Qa5 Qd7 QN QT QJ Qaf QU QG Qb1H QcD7 QaI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import QU Qaf.
Import Parameters.
Import QaX Qa5.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import QZ Qgk.
Import Qd7.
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
Import Qt5 Qr5 QG QQ Qaw QU Qab QZ Qh5 Qas Qa5 QN QT Qd7 QaX QkY QJ Qaf.
Import Qg2 QtU Qg6 Qpy.
Import QaI Qxu.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qg6 Qbe QQ QbX Qxu.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR Qd7 QcTJ Qa2 Qzr Qcy Qb6 Qaw Qa5 QU QIT QeW QcoQ QzA QcTN QcoR QcyL QaX QZg QGP.
Import Qg2 QtU Qg6 Qpy.
Import QaI Qxu.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qg6 Qbe QQ QbX Qxu.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR Qd7 QcTJ Qa2 Qzr Qaw Qa5 QU QIT QeW QcoQ QcTN QcoR QcyL Qxu Qg6 QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA.
Import Qg2 QtU Qg6 Qpy.
Import QaI Qxu.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qak.
Import asm.
Import Qaf QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qg6 Qbe QQ QbX Qxu.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR Qd7 QcTJ Qa2 Qzr Qaw Qa5 QU QIT QeW QcoQ QcTN QcoR QcyL Qxu Qg6 QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA QWA QecW QetJ QetL QetK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Theorem YmrR(start sys proc:T):mapped start ->reached QG.entry_call start Yae sys ->reached Yae sys Ycq proc ->exists e m sc,reached Yae sys YhO e/\Ya e(strlit "msg")m/\ reached Yae sys YcT sc/\Ya sc(strlit "m")m/\memory e=memory sc/\clock proc<clock sc.
Proof.
intros M Top At.
pose proof(YN _ _(proj1 M)_ _ Top)as Cs.
assert(Up:exists e,reached Yae sys YhO e/\clock proc<=clock e).
{ destruct(YlrE _ _ _ _ _ sys proc process_callers Cs At eq_refl(Yl1J start sys(proj1 M)Top _))as(c&u&m&ls&In0&Rc&Mc&Me&Enter&Ee&CE).
pose proof(Yas _ _ _ _ CE)as T1.
destruct In0 as[<-|[<-|[]]].
- destruct(Yl1L start sys(proj1 M)Top _ _ _ _ _ child_route_checked Rc eq_refl)as(en&R0&Steps).
pose proof(YPO _ _ _ _ _ Steps)as T2.
destruct(YlrE _ _ _ _ _ sys en creation_callers Cs R0 eq_refl(Yl1J start sys(proj1 M)Top _))as(q&v&m1&ls1&In1&R1&_&_&_&_&CE1).
pose proof(Yas _ _ _ _ CE1)as T3.
destruct In1 as[<-|[]].
destruct(Yl1L start sys(proj1 M)Top _ _ _ _ _ create_route_checked R1 eq_refl)as(e&R2&Steps2).
pose proof(YPO _ _ _ _ _ Steps2)as T4.
exists e;split;[exact R2|lia].
- destruct(Yl1L start sys(proj1 M)Top _ _ _ _ _ ordinary_route_checked Rc eq_refl)as(e&R0&Steps).
pose proof(YPO _ _ _ _ _ Steps)as T2.
exists e;split;[exact R0|lia]. }
destruct Up as(e&Re&T1).
destruct(YlrE _ _ _ _ _ sys e route_callers Cs Re eq_refl(Yl1J start sys(proj1 M)Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Yl1Q start sys(proj1 M)Top sc Rc)|].
exists e,m,sc.
split;[exact Re|split;[exact Me|split;[exact Rc|split;[exact Mc|split;[subst e;reflexivity|]]]]].
destruct Enter as(vs&_&_&Tick).
subst e;change(clock proc<=clock sc-1)in T1;lia.
Qed.
Theorem YmrS:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys proc msg,reached QG.entry_call start Yae sys ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->exists n,Yl proc msg 96=panSem.Word n/\w2n n<=262144).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei YmrQ)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Lengths)start sys proc msg Top R N Cut.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
set(lower:=0+1).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YNg start lower M(Yaa _ _ _ D)U1 P1)as Sources.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
destruct(YmrR start sys proc M Top R)as(e&m&sc&Re&Me&Rsc&Mc&Mem&Tsc).
destruct(QetL.process_exact start sys lower M Top Sources Warm(QetK.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack) (QetK.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)e m Re Me proc msg Cut R N)as(-> &Cell).
destruct(Lengths sys sc Top Rsc ltac:(lia))as(m1&Mc1&n&Cn&Short).
unfold Ya in Mc,Mc1;rewrite Mc in Mc1;injection Mc1 as<-.
exists n;split;[|exact Short].
rewrite Cell;unfold Yl in*;now rewrite Mem.
Qed.
End QetM.
Module QetN.
Import QcT5 QcyM.
Import Qg2 QtU Qpy QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak Qaj.
Import asm.
Import Qaf QU QiB QaM QaX QZ Qa2 Qa7 Qaj QsS Qbe QQ QbX Qai.
Import Qa5 QcTK QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qah Qaw Qa3.
Import Qai QY QJ QaH QbP QeG Qa2.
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
Import QAw QZ QN QT QU Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import QQ Qaj Qab QbP QvI QaH Qck QaA Qaf QG.
Import SourceSemantics.
Import Qah Qak QbX.
Import list.
Import Parameters.
Import QG QbP QfF Qap QaH Qao Qay.
Import QiB Qdx QY QNl QAR Qdg QcTJ Qac QvI Qa2 Qge QsS Qzr QcTK Qd8 QfP Qai QcTL Qaw Qa5 QU QIT QcoI Qkd QcoK QeW QcoQ QzA QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Import QAj Quf QcyL QaX QGP.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yae sys -> (forall proc msg,lower<=clock proc ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->YbR6 proc msg/\Ybw proc msg 40<=budget) ->lower<=clock s ->reached Yae sys prepared s ->YiQ9 budget start s.
Proof.
intros D start Top Fund Time Site0;pose proof(YPj start sys Top _ _ Site0)as Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yl1R start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YPj start sys Top _ _ At0)as At;pose proof(YPj start sys Top _ _ Enter0)as Enter.
destruct(Yl1S start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbR7 proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybw en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybw,Yl;rewrite Memory;exact Amount. }
pose proof(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Ye8 input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiQ5 en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiQ6 v child rec gas).
{ intros v Eq;apply(YiQ7 v child rec gas(YAY z v _ _ _ Eq Credit)).
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(Yaz YA preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YDx u s work(YN _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->Yit start lower ->reached QG.entry_call start Yae sys ->budget<=16777216 -> (forall proc msg,lower<=clock proc ->reached Yae sys Ycq proc ->Ya proc(strlit "msg")msg ->Ybw proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yae sys driver h ->exists ev rec gas,gas<=budget/\ QvI.root_credit h ev rec gas.
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YNg start lower M(Yaa _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Yl1F sys h(Yl1H start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YPj start sys Top _ _ At0)as At.
destruct(Yl1G sys x(Yl1H start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiQ9 budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1e start proc msg lower M Sources Warm Deploy Child Cut(YPj start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct(YjQI input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOt z x ev rec w gas(YAY post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qck.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QvI.root_credit last ev rec gas).
{ apply(Yj1E entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YkC x ev))as[Quiet|Busy].
- apply(YAY x t _ _ _);[|exact Launch].
exact(Yd8x x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj1G e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yj e));rewrite Frame;exact Mx).
assert(Ce:QvI.root_credit e ev rec gas)by(exact(YAY x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(YAY e t _ _ _(Yj1H e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YDr _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(YAY last h _ _ _ End Final)).
Qed.
End QetN.
Module QetO.
  Import QcT5 QcyM.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QU QiB QaM QaX Qa2 Qa7 Qbe QQ QbX Qai.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qah Qaw Qa3.
Import Qai QJ QaH QeG Qa2.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QvI QaH Qck QG.
Import SourceSemantics.
Import Qah Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QNl QAR QcTJ QvI Qa2 Qzr Qai QcTL Qaw Qa5 QU QIT QeW QcoQ QzA QcTN QcoR QAj QcyL QaX QGP QetN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem launch_credit input ctxt s0 k(sys x:T)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->reached QG.entry_call start Yae sys ->reached Yae sys Ycj x ->lower<=clock x ->exists ev rec gas,gas<=30000000/\QvI.root_credit x ev rec gas.
Proof.
intros D start U P Pack Setters Auth Top At0 Time.
set(budget:=30000000).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YNg start lower M(Yaa _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YPj start sys Top _ _ At0)as At.
destruct(Yl1G sys x(Yl1H start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiQ9 budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N.
destruct(Yj1e start proc msg lower M Sources Warm Deploy Child Cut(YPj start sys Top _ _ R)N)as(Op& [Small|Sys]);split;try exact Op.
- unfold budget;lia.
- unfold Ybw;rewrite Sys;unfold budget;change(30000000<=30000000);lia. }
destruct(YjQI input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOt z x ev rec w gas(YAY post z _ _ _ Same Fund)Geo Snap Store)as Launch.
exists ev,rec,gas;exact(conj Cap Launch).
Qed.
End QetO.
Module QetP.
  Import Qb3h QckJ QckL QOt QSR Q5T QchB QbE QaR.
Import HostMemory.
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
Import QfL Qb5 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qek QJ Qab QAq QcG Qau QaT Qae Qa0 Qcp.
Import alignment.
Import Qcji Qab.
Import lemmas.
Import QGS QY1 QOt QSR QnT QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QcK Qaa Qap QQ QaH Qgk QAi Qac QJ Qaj QkY QfF QaR QN Qae Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Import Qcdh Qau Qa0.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QT.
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
Import QZ Qaa QaE QnT QN Qau Qat QaT Qae Qa0 Qcp QOt Qby QaR QAq QZM QbE QSR Q5T.
Import HostMemory.
Import QcbA QQ QU QaQ Qcjm Qa9 QSR Q5T QY1 Q5l Qcjn QckL QckM Qcjy Qckb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[96].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yjm:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=YqH s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(Yne s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns -> (forall a,YD fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yl;apply K;unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjy.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QY1.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(Q5l.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YCi in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitw s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(Qcjn.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(Yihl s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ycg(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(QckL.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(Yihl s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbC s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeV tx log s ->(untouched_message msg)s tx fence ->YeV tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YiuC s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YZm s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yav en).
{ refine(YN7 s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:YqH en tx fence).
{ destruct St as(St&_);refine(Yitt s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YDj fin t tx log End Jf))|].
change((untouched_message msg) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikW e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeV tx log e ->(untouched_message msg)e tx fence ->YeV tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yl;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Qckb.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
  Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yn s hp ->off<=168 ->~List.In off message_offsets -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(Yne s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End QetP.
Module QetQ.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai Qaf QJ Qcw QaR QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaD Qb5 Qas QZ QT QJX QJs QU Q2G Qb3 QaE QQ Qac Qek QJ QcG Qae Qa0.
Import alignment.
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
Import QaD Qas QZ QT QU Q2G Q3u Qb3 QaE QQ Qac Qek QJ Qab Qaj Qca5 Q7P QcG QkS QPC Qae Qby QFq QxM.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby QaR Qb5 QQ QN QT Qap QcG Qaj QbN4 Qab QaU QcK QJ Qaf QY Qf2 QdF Qak Qac Qae Qad QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu Q1B QcHe Qdv QbM2 QkY Qai Qek Qw2 Qas QG.
Import QOt QY1 Q5l Qcjn QcbA QckM Qcjy QxH Qx7 Qio QcG Q08 Qca5 Qca6 Qb49 Q9K QetP QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE.
Section Words.
Context {Yjm:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition fee_rows(msg tx log fence:word 64)(s:T):=YeV tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yn in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(YuI s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yn;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YP<=w2n tx ->fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YP<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
  Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qeh.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(Yepu getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YbC en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:YbC u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yzb en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns Yxp tab key val value Mu Region ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After ltac:(unfold Yxp,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeU(strlit "get_account")=true/\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycg 20 owns sender ->Ycg 20 owns recipient -> (forall u,reached move en commit u ->YbC u log) ->YbW bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(Below:w2n log+YP<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YRq u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YhJ u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaP _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Ycg 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YLI en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YId en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YI _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yive en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Words.
End QetQ.
Module QetR.
  Import lemmas.
Import QGS QY1 QOt QSR QaE QetP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qaa Qap QaG QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeV tx log s/\(untouched_message msg)s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia) (fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_journal Ya4).
{ refine(Yhhg en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Words.
End QetR.
Module QetS.
  Import QaE QXH Qcji QY1 QnT QetP QetR QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QGS Qcb9 Qcb3 QRj QAm QaU.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->off<>96 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C N96 Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Words.
End QetS.
Module QetT.
  Import Qcji QY1 QaE QetP QetR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGS Qcb9 Qcb3 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Words.
End QetT.
Module QetU.
  Import alignment.
Import QZy Qcjn Qcji QSR QbKx QcH Qio QetP QetR QXH QYy.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM Qak QdF QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 Qap QUS QDI QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QbKx QhA QDI QcH Qa0 Qbm QbKy QcbB.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitw s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaL dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Words.
End QetU.
Module QetV.
  Import Qcji QY1 QetR Qcjo QetP QetU QbL2 QFM Qcu QaG Qw3 QRx QRj QXH Qig QLH Qaca QbL1 QYy Qaq.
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
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS QaD QaT Qa9 QQ QN QT QJ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qx9 QAm Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QQ QJ Qr5 Qaq QaH QfF QkY QcK QaD Qb3 Qas Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT.
Import QGS QJm Qcb9 Qa9 Qap QUS Qaq.
Import extra.
Import QaT Qat QhA Qag QcbB.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YAt s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End Words.
End QetV.
Module QetW.
  Import Qcji QY1 QnT QaE QetP QetR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Words.
End QetW.
Module QetX.
  Import QcbK Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcjr Qcjs QetP QetR QetS QetT QetU QetV QetW QYy QZy QhA QcbE QcbF QaD Qas QUS Q0q Qgk QcK QXH Qaq QGS QfO Qht QJ QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qb3 QaG Qht QaH Qdg Qgk QAi QJ Qab Qaj QQt QcG QfO QkY QfF QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
End Tail.
End Words.
End QetX.
Module QetY.
  Import Qcjh QY1 Qcji Qcjt QaE QetP QetR QetX Qcju Qcjw QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Qm6 QbL0 QcbK QEs QYy QLH QZy QhA QcbE QcbF Qas QUS Q0q Qgk QcK QXH Qak QGS QJ Ql4 QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qm6 QU QaG QQ QaH Qdg Qgk QAi Qac Qbr Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->Ytl after msg bs ->YQp after msg stop ->YdH after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YfoV depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Ybz Ya4 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call frame 112 msg Active(Ycr call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ytl call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdZ raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yitn call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Words.
End QetY.
Module QetZ.
  Import QOt QSR QY1 Qcjy QaE QnT Qaz QetP Qck8 Q9N QcDy Qca QbK Qf5 Qdb Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS QfO Qht Qad Qae Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4B Qbf Qaj Qab QUz Qaq QaU Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qck7 QKD QVk.
Section Words.
Context {Yjm:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check YuS account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeV tx log u/\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Yfm(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDt s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,YuS q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YHz sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YVC input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yez body call Live body).
{ refine(Y3E body call Live(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(Ybz body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Yep6 body call Live lower YuS account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Words.
End QetZ.
Module Qeta.
  Import Qck9 Q5l Qa4 QnT QSR Qaz QetP QetZ Qck8 Qck4 Qat Qah QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaV Qan Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNR QbJe QXv QaR QKD QVk QkY Qa9.
Section Words.
Context {Yjm:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->Yjf entry written second ->loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yiu6 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof(Yv7 entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yo(auth_row written a0))with written in L;lia. }
destruct(Yfjr entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbU _ _(YbM _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Words.
End Qeta.
Module Qetb.
  Import QckG Qcjn QOt QSR QbZ Qcji QcbA QetP QetR Qck8 Q9N Qck4 Qck5 QckE.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 QUS QDI QcbA Qb4Y Qa0 Qbm Qck7 QVk QkY Q7D Qap QcH Qek QcbB QfA QbZ QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI QckF.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Ydl call tx) ->YeV tx log call ->(untouched_message msg)call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->(live z/\Ydl z tx) /\YeV tx log z/\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YM9 side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaL) /\Ycg(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeV tx log z/\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yi6 call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaL Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Words.
End Qetb.
Module Qetc.
  Import Qck9 Q5l QY1 QckI Qaz Qcjy QetP QetZ QU Qb5 Qck5 Q9N Qck4 Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qo3 Qav Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D Qau QZM Qa9.
Import QckN QJl QbjT Qek QcH Qo3 Qag Qav Qmv Q2c QG Qab.
Import lemmas.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")YmX root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Ycg 32 larger hp/\(Ydl s tx ->Ydl en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(Yne _ hq hp Hq H)as ->.
destruct(YiuA s t hp clen _ _ _ ret Ms H Cap Clen(Y6j start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(YmB hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgqF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YD].
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Words.
End Qetc.
Module Qetd.
  Import Qck9 Q5l QY1 Qaz Qcjy QetP QetZ QU Qb5 Qck5 Q9N Qck4 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP QkM Qby QetP Qetc.
Section Words.
Context {Yjm:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Ydl x tx in(forall en x y v dst desc,reached root s YiK en ->reached YiK en(Yh guestFn_jset)x ->Ycg 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Ydl(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YiuE en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl)))) (message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yen t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Words.
End Qetd.
Module Qete.
  Import QaT Qck9 Q5l QY1 Qio Qcjy QckM Qa0 QetZ.
Import QbK1 SiteTracker QaV Qb3.
Import QckQ QckU QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ QetP Qetd QU Qck5 Q9N Qck4 Qw2 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP Qby QetP Qetc.
Section Words.
Context {Yjm:MessageWords}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL call ->reached YcL call Yjr hs ->Ya hs(strlit "authority")key ->Ycg 20 owns key ->lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbW bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcL call(Yh guestFn_jset)x ->YbC x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Ydl x tx ->(live R y/\Ydl y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Y8 _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVo call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ylb)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex YiK en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Words.
End Qete.
Module Qetf.
  Import Qck9 QckM Qcjy QJs QJX QetP QetZ Q9N QckW QckX QPC Q2G Q7P QFq Q3u QckT Qdv QbM2 QckS QcDi QiN Qck4 Qck5.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qek Qb3.
Import panLang.
Import Q7P QFq Q3u Qaj Qby.
Import QPC QkM Qx9 QAm Qdv QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QfO Qht QaD Qae QfA Qb3 Qas QZ Qac QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae QxM QbE.
Import QGS QJm Qcb9 Q2G Qa9 QUS QcbA Qb4Y Qck7 QVk QkY Q7D Qap Qek QcbB QfA QfO Qht.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbC en log ->mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Ydl en tx ->Ydl t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Ydl en tx ->Ydl x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YiuH start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y3J en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbC u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YiuI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yzb en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yxp dst key val value Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End Words.
End Qetf.
Module Qetg.
  Import Qck9 QY1 Qcjy QetP QetZ Qck8 Q9N QcDy QZM Qby QckZ Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QJ QQ Qdx QkY QtS QfO Qht Qad Qaa QU Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb12.
Import Qc7 QhA.
Import QGS Qcb9 Qcb3 Qap Qaa QcK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck7 QKD QVk.
Section Words.
Context {Yjm:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YDt ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YiuK s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YIH sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(Yne sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YHz sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End Qetg.
Module Qeth.
  Import Qckb Qck9 Qa4 QnT Qag QetP QetZ Qck8 Q9N QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV QcK.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD Qmv Qaa Qae Qad.
Import QpI SiteTracker QVk.
Import QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5.
Import Qck2 Qcdh QcDx QsA Qy4 Qag Qhr Qca QkM.
Section Words.
Context {Yjm:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Ydl entry tx ->cache_below entry written -> (live t/\Ydl t tx) /\cache_below t written/\ (loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhie head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YqA _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yv7 entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikY entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End Qeth.
Module Qeti.
  Import Qck9 QckB Qcjn Qcjy Qio QaT QetP QetZ Qeta Qck8 Q9N Qck4 Qck5 Qb3 QU Qaq Qckf QbJf Qek QaR Qat Qah QQ QcK Qap QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D QZ Qa9.
Import Q9s Qckg QWs QbNM QaB QRD Qr8 QckE QaD Qas QDI Qdt QhA.
Section Words.
Context {Yjm:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yng x ->QJ.entry_call x(strlit "recover_authority")[Yt4]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Ydl x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yk7 owns key)written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Ydl t tx/\Ycg 20(Yk7 owns key)key/\ (loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Yng(strlit "recover_authority")[Yt4])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Yng child[Yt4]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(YdG u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(Yfuy call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaG _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YT3 warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YCt call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yk7 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yk7 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDt fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Yng[Yt4]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qeti.
Module Qetj.
  Import Q5l QY1 QOt QSR QaE QnT QhW QetP Qck8 Q9N QcE2 QcE0 Qck4 Qck5 QQZ Q7D Qa4 Qah QfF Qaj.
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
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaT Qa9 QY QQ QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC Qhr Qx9 QAm Qcw Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K Qah QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae Qas QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ Qan QhW Qh9 QY Qbo QAD.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbJ0 QaEz Qgk Qdg Qap QcHe QdZ QckA QbNL Qaa QkY Q7D QZ QZM Qlq Qa9 QAD.
Import Qck7 Q7q QRj QKD QVk Qck9 QetP QetZ.
Section Words.
Context {Yjm:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry/\Ydl entry tx ->(live t/\Ydl t tx) /\ (owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeV tx log entry ->(untouched_message msg)entry tx fence ->YeV tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y6O entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y9i input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yie after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YHk _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ydyt input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhii entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qetj.
Module Qetk.
  Import QSR QY1 Qcjy Qaz.
Import Q5l QetP Qck8 Q9N QcEe QcER Qck4 Qw2 Qck5 Qag Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ Qb5 QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM Qx9 QAm Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qa6 Qbz Qaq Qio QaH QfF QkY QcK QkM QfK Qeu Qak QdF QaD Qae QfA Qb3 Qas Qaa Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QUS Q2H QDI Qaq Qbo Qc7 QcbF Qck7 Qck9 QcDV QKD QVk QZM Q7D QyN QetP QetZ.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex u/\Ydl u tx).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(YhjQ s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhi0 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhjl s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Ywj s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yv7 s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached YcL origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key YdE YcL=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qetk.
Module Qetl.
  Import Q5l QY1 QOt QSR QaE QetP Qck8 Q9N QcDy Qckk Qck4 Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas QfA Qgk Qby Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhA QaG QS7 QRj Qak Qw3 Q7D QZJ Qap QyN Qmv.
Import QHK QbI.
Import Qck7 QGS Qcb3 Qcb9 QbRb Qbf Ql3.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Ydl call tx ->(live t/\Ydl t tx) /\ (w2n log+YP<=w2n tx ->YeV tx log call ->(untouched_message msg)call tx fence ->YeV tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yjq pl bo a \/Yi4 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YiuR x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YHz call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YwO call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(Y1L frame Fr).
Qed.
End Words.
End Qetl.
Module Qetm.
  Import Qck9 QY1 Qcjy QnT QetP QetZ Qck8 Q9N QcDy QZM Qck6 QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU Qbo QaV QcK Qbk.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD QbJb QbJZ QfO Qht Qmv Qaa Qad Qbk.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5 QbK1 QcDj QcDJ QeS QkM.
Section Words.
Context {Yjm:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yjr=[] /\ allcalls(strlit "validate_authorization_checks")Yjr=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Yg9 head ->lreach Yg9 head Yjr m ->evaluate(Yjr,m)=(r,last) ->YaX r ->lower<=clock last -> (forall q f xs u b ls rt o t,YLN f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDt s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Ygi _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybpf q=true ->lreach Yjr m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(Yfjn start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfji s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Y8 _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yv7 s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(YmB _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Ywj s mid written second hp _ Pair H Top(YmB _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(Yne s h0 hp H0 H)as Eq0;subst h0.
refine(YHz s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(YmB _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YwO s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yac hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yjr m YXC mid)by(exact(Yqu _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEx YXC mid Joint(fun _=>false)Yiu2 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Y8 _ _ _ _ Caller)as VC.
pose proof(Ybz _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yiu3 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhiP m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qetm.
Module Qetn.
  Import QaE Qcjx QckB Qcjy Qcji QetR QetY Qeta Qio QckH Qetb Qck1 Qck8 QckV Q9N Qete QckY Qdv Qetf QdF Qcka QcDo Qetg Qck4 Qck2 Qckc Qaw Qeth QcDt Qck5 Qckd Qca QkM QcDJ Q9s Qckh Qeti QckG Qag Qa6 Qcvc QDI Qetj.
Import Qck9 Qckj Qbz QKM QaD Qas QetP QetZ Qetk QAD Qgn Qckf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK Qcu QQt QRa Qaw QtS QfO Qht QcG QaR QbKo QkY QaD Qb3 Qas Qgk Qby Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qai Qbk ProtectedGlobal Qag.
Import QAD QEs QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QZJ Qb3 Qap.
Import QKD QHK.
Import QbLt Qat SiteTracker QVk QbLI.
Import Qckl Qck7 Qckm QetP Qetl Qcju Qcvd QQZ QXd QQs QbJ6 QyN Qcq Qmv Qbo Qab.
Import QdZ Qan QaR Qai QkY QS7.
Import Q7D Q4D Qbk.
Import QEs QYy QLH QKM QZy QhA Qek.
Import Q6w QDI.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qaw Qaa QcK QXH Qw3 Qcu Qag Qaq QGS QtS QfO Qht QJ QVV QJm Qx9 QSb Qdv QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw Qb3 Qbk QaG Qht QQ QaH Qdg Qgk QAi Qac Qai QJ QaU Qab Qaj QQt QcG QtS QfO QkY QfF QY QaR QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qckn QbJf Qek QfO.
Import Qcko Qckq Qckr QcDn QeS SiteTracker QKD QXd QpI.
Import QetP Qetm.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,Yi4 frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->Yis start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Ytl after msg bs ->YQp after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbC x log) ->Ydl after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbk.reached_byte_order _ _ _ _ Global),(Qbk.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yz2 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfpH call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfh4 head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y60 frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Ydl x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)x/\Ydl x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yk7 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Yg9 head Yng sc ->QJ.entry_call sc(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach Yng sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Ycg 20(Yk7 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitz after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfh4 head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yen y bs tx msg fence first(Yk7 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcL call b entry ->mapped entry -> (forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key YdE YcL=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Ycg 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YlP ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yk7 owns selected in YLN f=true ->List.In f loop_readers ->lreach Yg9 head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(YiuO f)key/\Ycg 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key).
{ intros field x Vis Ne.
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YiuP entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Yg9 head Yng sc ->P sc ->lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Ycg 20(Yk7 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lq))as Mu.
destruct(YiuW sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YTm Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuZ head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuV head sc y o lower P(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y9B check[Yt4;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yk7 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YqE f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuU head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiZ f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Ydl x tx ->(live y0/\Ydl y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YiuM _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(YhiV m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Words.
End Qetn.
Module Qeto.
  Import Qcji Q5l Qcjq Q4C Qw2 Qio QetP QetR QetW QAD Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ QaE QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK QkM Qeu Qak QdF QaD Qae QfA Qb3 Qas Qac Qaz QcG QaV QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QKM QUS Q2H QDI Qaq Qbo Qc7 QAD.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qeto.
Module Qetp.
  Import Qcji Q5l QnT Qcjq Q4C Qw2 QhW Qio QetP QetR QetW QAD QfF Qaj.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qx9 QAm Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3 QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo QAD.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Words.
Context {Yjm:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End Qetp.
Module Qetq.
  Import Q4D Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcvh Qcvi QaE QetP QetR QetS QetT QetU QetV QetW Qeto Qetp.
Import QRx QYy QKM QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qln QcK QXH Qv7 QCX Qcu Qak Qag Qaq QGS QfO Qht QsQ QJ Qch Qig QVV QJm Qx9 QSb QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qb3 QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QfO QkY QfF QY QN QG Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qcvf QaH.
Import QetP QetX.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->QetX.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(Yto after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd2Q depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yl in*;rewrite Mem;exact NZ)ltac:(unfold Yl in*;rewrite Mem;exact Env)ltac:(unfold Yl in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End Qetq.
Module Qetr.
  Import Qcju Qcjw QyN Qmv Qab QhN QaR Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QhN QaR Qai QkY QS7.
Import Q4D Qbk.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg QetP Qetn.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd Qay Qao QSR Q5T QOt QetP QetR QetY Qetn Qetq.
Section Words.
Context {Yjm:MessageWords}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->YeV tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yds(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ylb _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,YeV tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->YeV tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(Yaz YA preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YDx p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
refine(YvO start p depth en cut child _ M(Qaw.Yaa _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(Yto p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yz2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End Qetr.
Module Qets.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV QJm Qx9 QSb QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qxd Qcvg Qcvk Qclf Qclz QetP Qetr QetQ.
Import Qaf QdF QiX Q3W QaI QetI.
Section Words.
Context {Yjm:MessageWords}.
  Theorem YmrT input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Ycj x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YF x child ->forall m,Yl u child 112=panSem.Word m ->~YiP u m ->Yfue u) ->forall site v args,reached prologue u site v ->YJ site(strlit "run_precompile")args ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)start v/\ fee_rows msg tx log fence v/\YF x child/\Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yas _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YhJ s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YmrO input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YmrM Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qets.
Module Qett.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV QJm Qx9 QSb QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qxd Qcvg Qcvk Qclf Qclz Qetr QetQ.
Import Qaf QdF QetP Qcxj Qcxl Qcxp Qcxq QAD.
  Import QiX Q3W QaI QetI.
Section Words.
Context {Yjm:MessageWords}.
  Theorem YmrU input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Ycj x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 -> (YF x child ->forall m,Yl u child 112=panSem.Word m ->~YiP u m ->Yfue u) ->forall site v args,reached prologue u site v ->YJ site(strlit "run_precompile")args ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start v/\ fee_rows msg tx log fence v/\YF x child/\Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(Yas _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjNp input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep Ts)as((LiveS&Fields&FeeN&_&Active) &_&Cells&_).
assert(FeeS:fee_rows msg tx log fence s).
{ split;[exact(proj1 FeeN)|split;[exact(proj2 FeeN)|]].
apply(message_words_keep p s msg);[|exact KeptP].
intros i I;apply Cells;unfold message_offsets in I;cbn in I;intuition lia. }
destruct Open as(Origin&Names&_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YhJ s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YmrO input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YmrM Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site) (conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qett.
Module Qetu.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL QcK QXH Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH Qgk QAi Qai QJ Qab QQt QcG QkY QbL QfF QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D Qad QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI Qcxn Qcxl Qcxj Qcxp Qcxq QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL QcK QXH Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH Qgk QAi Qai QJ Qab QQt QcG QkY QbL QfF QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D Qad QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL QcK QXH Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QaG Qah QQ QaH Qgk QAi Qai QJ Qab QQt QcG QkY QbL QfF QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QSb Qad Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg QaI Qgk QaH QaX QczQ QbL.
Import byte.
Import Qll QDe QpG QpI Qdx QdI QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qap QaG Qah QQ Qai QJ Qab QN QG Qad QFj QH8 Qca QcK Qxd Qaf Qaq QjJ Qkm.
Import SiteTracker QoQ QiX QbF.
Import QJu Qf1 QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdI Qaf Qaq QJ QN QAM Qa6o Qa2i QaA4 QdbW QjF Qaci.
Import IRBackCapBuilderShift QLq QczQ Q3W Qd1g Qcxn Qcxj QT8 Qca.
Import QdaH QdbX QetI QetP QetQ QetM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
    Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YJ c(strlit "run_precompile")args ->frame_values x) ->pairs_ok prologue en.
Proof.
intros C Values.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Y8 _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YzE)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
  Theorem YmrV input ctxt s0 k(x u z0 p:T)r msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->YbI start(0+1) ->YjRL start(1+1) ->2+1<=clock z0 ->Y9N start x p msg \/YapQ start x p msg ->reached Ycj x prologue u ->Yj u=Yj x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error -> (forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiP u m ->Yfue u) ->w2n msg+176<=scratchStart/\ forall site v args,reached prologue u site v ->YJ site(strlit "run_precompile")args ->exists child,YF x child/\Yl x child 112=panSem.Word msg/\Yl v msg 96=Yl p msg 96.
Proof.
intros D start U P Seeds Ret2 Late Cases Pro Same Run NoErr Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yas _ _ _ _ Pro)as Tu.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
destruct(Ycd _ _ _ U P)as(U2&P2).
set(W:=(fun i v=>v=Yl p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct Cases as[Launch|Launch].
- assert(Seeds2:YbI start(1+1))by(intros high H;apply Seeds;lia).
destruct Ret2 as(Systems&Txs&Rest&_).
destruct(YjNl input ctxt s0 k 1 x p msg D U2 P2 Systems Txs Rest ltac:(lia)Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9M start(1+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
split.
{ pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qett.YmrU W input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x f D U2 P2 Seeds2 Rp Orders OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above f m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists f;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
- destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc&Mc&Enter&Route).
pose proof(Yas _ _ _ _ PX)as Tpx.
destruct(YjdJ input ctxt s0 k 1 p msg child D U2 P2 Ret2 ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Route)))))))))))). }
split.
{ pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qets.YmrT W input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x child D U P Seeds Rp OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia) (fun Ac=>fun m Hm=>Above child m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists child;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
Qed.
End Qetu.
Module Qetv.
  Import QdZ Qan Qcvb QhN Qai QkY QS7 Q7D Qm6 QbL0 Q4D Qbk QEs QYy QLH QZy QhA Q6w Q4C QaD Qas Qaz QUS Q0q Qgk QcK QXH QCX Qaq QGS QJ Qch QVV QJm Qx9 QSb QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qm6 Qbk QaG QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab QQt QcG QkY QfF QY QN QG Qby Qbb QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcvd QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation initial_dispatch_sites:=(Qcvd.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Theorem YmrW input ctxt s0 k(after last:S)rv frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YE bs)(Yds(YE bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yl after frame 112=Word msg ->YdH after frame msg ->Ytl after msg bs ->YQp after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(rv,last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yl depth frame 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Facts:Ytl en msg bs/\Yl en frame 168=Word w/\YAt en msg w).
{ refine(Yfon depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yl;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yl in*;rewrite Mem;auto.
- unfold YAt,Yl in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(YfoV depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(Ybz Ya4 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd2Q depth x frame msg te q(proj1 Md)Cur(Ycr depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbH _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qetv.
Module Qetw.
  Import Qcju Qcjw QyN Qmv Qab QhN QaI Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Ql4 Qig QVV Qw2 QJm Qx9 Qcb8 QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr Ql4 QJ Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QhN QaI Qai QkY QS7 Q4D Qbk Q6w Q4C QaD Qas Qaz QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QYy QZy QhA Q6w Q4C QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Ql4 Qig QVV Qw2 QJm Qx9 QSb QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr Ql4 QJ Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg Q22 QcmH QcxE.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd QSR Q5T QOt Q22 QcmH Qcws Qcwz QcxE QcxH QcxI QcxJ.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem YmrX input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya4 depth ->Yx depth=Yx p ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->cut<=clock finish ->depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)finish.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time To Entry Body T.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yds(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ylb _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Qetv.YmrW start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p last rv child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as(Sa&Sb).
assert(Sites:YjN7 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child).
{ split.
- intros d Hit;exact(Sa d(reached_trans _ _ _ _ _ _(Yto p)Hit)).
- intros d en Hit;exact(Sb d en(reached_trans _ _ _ _ _ _(Yto p)Hit)). }
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
refine(YvO start p depth en cut child _ M(Qaw.Yaa _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(Yto p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Body);pose proof(Yas _ _ _ _(reached_trans _ _ _ _ _ _(Yto p)To));lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yz2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body ltac:(destruct raised;simpl;auto)ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
exact End.
Qed.
End Reads.
End Qetw.
Module Qetx.
Import QYy QZy QhA Q6w Q4C QaD Qas QUS Q0q Qgk QcK QXH QGS QJ Ql4 QVV QJm Qx9 QSb Qdv QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qb3 QaH Qdg Qgk QAi Qai Ql4 QJ Qab Qaj QQt QcG QkY QfF QN QG Qby QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb Qx9 QOt QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI QcxJ Qdc Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 QaD QaJ Qcwr QcwF QcwD QcxO Qd1R QcwG QclA Qclt Qckt QAm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg Qan Qa2 Qcl9 Qd1T Qd1U QcdP QcdH QGS Qcws Qdg Ql4 Qd1V QeK QzU.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd12.
Theorem YmrY input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish h last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->QT8.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(YaA,p)=(rv,last) ->cut<=clock last ->reached preparation p Ya4 depth ->Yx depth=Yx p ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->cut<=clock finish ->reached YaA p Yle h ->Yj h=Yj finish ->YjY8 finish.
Proof.
intros D start U P Rp Open Run Cl To Entry Body Cut Hh Hf.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp&_&_&_&Php&_&HpHi&BsTx&_&_&_&_&BsN&_).
assert(WsN:exists w,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w)).
{ destruct Open as(_&_&_&_& (_& (w&item&_&_& (? &_&_&_&_&Wn&_) &_) &_) &_);exists w;exact Wn. }
destruct WsN as(w&Wn).
set(W:=Build_ReadPieces(fun _ _=>False)(fun a v=>v=memory p a)w bs).
assert(ClearW:@reads_clear W bs tx msg p).
{ intros h0 os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 Pc;destruct Pc. }
assert(BoundsW:forall b len,@read_piece W b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx)by(intros b len Pc;destruct Pc).
pose proof(@ordinary_open_reads W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open ClearW BoundsW)as OpenW.
assert(Kept:@reads_kept W log(@QcxI.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[intros b len Pc;destruct Pc|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]]. }
destruct(@Qetw.YmrX W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish last rv child raised v D U P Rp OpenW Kept Run Cl To Entry Body Cut)as(L0& (Links&Journal) &St&_).
destruct OpenW as(Orders&Origin&Names& (Layout&_) &_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
set(owns:=@QcxI.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[exact(Sub _ _ I)|right;exact I]).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish L0)as(Live&_).
assert(NamesH:YbC h log)by exact(Names _ _ Hh).
assert(NamesF:YbC finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(Active:Yak finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(YeA finish bs tx msg fence first _ owns(proj1(proj1 Live))Sub).
destruct(Yitp finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Src ltac:(lia)NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YXP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qetx.
Module Qety.
Import QYy QZy QhA QAD Q6w Q4C QaD Qas QUS Q0q Qgk Qaa QcK QXH QGS QJ Ql4 QVV QJm Qx9 QSb Qdv QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QZ QT Qbk Qah QQ QaH Qdg Qgk QAi Qac Qai Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qbb Qcp QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb QaE Qx9 QOt QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI QcxJ Qdc Qce Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 QaD Qaa QbH Qav Qfd Qe3 QaJ Qcwr QcwF QcwD QcxO Qd1R QcwG QclA Qclt Qckt QAm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qqg Qan Qa2 Qcl9.
Import Qd1T Qd1U QcdP QcdH QGS Qcws Qdg Ql4 Qd1V QeK QzU.
  Import QaEz QTx QcwF Qcxj Qcxl Qcxp Qcxq QcyY Qcxg QdBE Qd6N.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:check_marks[]Ya4=true/\Yg8 Ya4=true/\excludes_site Ynb Yno Ya4=true.
Proof. vm_compute;auto. Qed.
  Import QzU Qd12.
Theorem YmrZ input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h:S)child v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->reached preparation p Ya4 depth ->Yx depth=Yx p ->evaluate(Ya4,depth)=(YdZ true v,finish) ->cut<=clock finish ->reached YaA p Yle h ->Yj h=Yj finish ->YjY8 finish.
Proof.
intros D start U P Rp Orders Open To Entry Body Cut Hh Hf.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YHk start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:QAD.wrapper_packet_origin start cut Ya4 depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Depth))))))). }
destruct(Qcxg.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD ltac:(unfold Yl;rewrite MemD;exact Env)ltac:(unfold Yl;rewrite MemD;exact Empty)ltac:(unfold Yl;rewrite MemD;exact Zero) (YKr p depth msg ltac:(unfold Yl;now rewrite MemD)Place)BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&_&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yav h)by exact(Ycc finish h Hf Links).
assert(NamesH:YbC h log)by exact(Names _ _ Hh).
assert(NamesF:YbC finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yak finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(YeA finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(Yitp finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)as(address&prior&Rows&Below).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj Links(conj Geo(YXP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows))).
Qed.
End Qety.
Module Qetz.
  Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QG Qak QQ QY QgW QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QfF Qgk Qdg Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qat Qby QN QT QJ QG QQ QY QaX Qac QaT Qaw Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ QG QQ QY Qac QaT Qaw Qab QaI QNI QYN Qb1F QlT Qxd QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Import asm.
Import panLang.
Import QiB QbX QaM QaI QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import alignment.
Import QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QiB QaH.
Import QbX.
Import Qby QN QT QJ QG QQ QY QaX Qac QaT Qaw QaI Qab Qat QtT QfF Qgk Qas.
Import ffi.
Import QY QaX QaT Qaw.
Import Qab Qat.
Import QKL QNI.
Import QQ Qac Qas.
Import QaH Qak QiB QbX QaM QN QT QJ QG Qb1H QcD7 QaI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF.
Import extra.
Import option.
Import list.
Import Qgk.
Import QY.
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
Import Qt5 Qr5 QG QQ Qaw Qab Qh5 Qas QN QT QaX QkY QJ.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR Qdg QcTJ Qa2 Qcy Qb6 Qaw QeW QcTN QcoR QcyL QaX QZg QGP.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR Qdg QcTJ Qac Qa2 Qaw QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR Qdg QcTJ Qac Qa2 QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QWA QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL QcK QXH Qak QGS QJ QJm Qx9 QSb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI Qcxl Qcxj Qcxp Qcxq QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL QcK QXH Qak QGS QJ QJm Qx9 QSb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL QcK QXH Qak QGS QJ QJm Qx9 QSb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qaw QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QSb Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg QaI Qdg Qgk QaH QaX QbL.
Import byte.
Import Qll QDe QpG QpI Qdx Qaw QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qap QQ Qac QJ Qab QY QN QG QFj QH8 QcK Qxd QE6 QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QAM Qa2i QjF Qaci.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR Qdg QcTJ Qac Qa2 Qcy Qb6 Qaw QeW QcTN QcoR QcyL QaX QGP.
Import QcTQ QcJ IRBackCapBuilderShift QLq.
Import QetI QetM QetO Qetu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qd1g Qd12 QdBH QeoT.
Local Abbreviation undo:=(Yh guestFn_state_restore).
  Theorem Ymra:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yae sys ->reached Yae sys preparation p ->YbZ preparation p undo QFh.YIf).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_))E start sys p Top At x r t w Path Mx.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call _(0+1)U1 P1)as(U&P).
change(0+1+1)with(1+1)in U,P.
destruct(Meter 0 U1 P1)as((_&Cuts) &_).
destruct(Cuts(N.le_0_l _))as((_&Ret2&_) &_).
change(0+1+1)with(1+1)in Ret2.
destruct(Ymjn start sys p(proj1 M)Top At)as(Rp&PP&msg&Cases).
assert(Rq:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Top At).
pose proof(path_mapped _ _ _ _ M Rq)as Mp.
destruct(Ymjk p x(proj1 Mp)Path)as(depth&finish&h&exn&Ad&Mem&Raised&Ah&Hf&Xf).
assert(Lf:3<=clock finish)by exact(Ykim 3 s0 k Ya4 depth _ finish E(reached_trans _ _ _ _ _ _ Rq Ad)Raised).
assert(Lp:3<=clock p).
{ pose proof(evaluate_clock _ _ _ _ Raised);pose proof(Yas _ _ _ _ Ad);lia. }
pose proof(reached_trans _ _ _ _ _ _ PP Ah)as Hh.
assert(Live:YjY8 finish).
{ destruct Cases as[Made|(child&Route)].
- destruct Made as(o&ls&rt&child&t0&w0&lw&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&Rw).
pose proof Ret2 as(Systems&Txs&Rest&_).
destruct(created_message_opened input ctxt s0 k 1 w0 o t0 p lw ls rt child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&_&_&Entry&Inc&OpenS&_).
pose proof(Y9M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
exact(Qety.YmrZ input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p depth finish h child exn D U P Rp Orders OpenS Ad Mem Raised ltac:(lia)Hh Hf).
- destruct(YjdJ input ctxt s0 k 1 p msg child D U P Ret2 ltac:(lia)Route)as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
destruct(evaluate(YaA,p))as[rv last]eqn:Run.
pose proof(Ykim 3 s0 k YaA p rv last E Rp Run)as Ll.
exact(Qetx.YmrY input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p depth finish h last rv child true exn D U1 P1 Rp OpenS Run ltac:(lia)Ad Mem Raised ltac:(lia)Hh Hf). }
refine(QdM5.live_entry_credit finish x _ Live(eq_trans Xf Hf)r t w).
change(mapped(Yj finish));rewrite<-Hf,<-Xf;exact Mx.
Qed.
Theorem Ymrb:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys p,reached QG.entry_call start Yae sys ->reached Yae sys preparation p ->YbZ preparation p undo QFh.YIf).
Proof.
refine(YRr 3 _ _ Ymra _).
intros input ctxt s0 k C B start sys p Hs Hp x r t w At M Run N W.
pose proof(Y1h _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs(reached_trans _ _ _ _ _ _ Hp At)))as Cs.
refine(B(raised 3 sys)(raised 3 p)(Yvq 3 _ _ _ _ Hs)(Yvq 3 _ _ _ _ Hp)(raised 3 x)r(raised 3 t)w(Yvq 3 _ _ _ _ At)M(YBl 3 _ _ _ _ Run N)N _).
rewrite(Y1Y _ 3 undo x Cs);exact W.
Qed.
End Qetz.
Module Qeu0.
  Import Qby QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Import Parameters.
Import QG Qak QY QgW QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk QaG Qap.
Import Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ QdI Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qat Qby QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ Qag QG QY Qac QaT Qaw Qab QaI QNI Qb1F QlT Qxd QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qck QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QiB QbX QaM QaI QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import Qof QfF Qgk Qck.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG.
Import asm.
Import QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QiB QaH.
Import QbX.
Import Qck.
Import Qaa Qby QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaI Qab Qat QtT Qof QfF Qgk Qas.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qat.
Import QKL QNI.
Import Qag Qac Qas.
Import Qck QaH Qak QiB QbX QaM QN QT QJ Qaf QG Qb1H QcD7 QaI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qck.
Import extra.
Import option.
Import list.
Import QZ Qof Qgk.
Import QY.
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
Import Qt5 Qr5 QG Qaw Qab QZ Qh5 Qas QN QT QaX QkY QJ Qaf Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 Qge Qcy Qb6 Qaw QeW QzA QcTN QcoR QcyL QaX QZg QGP Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR QcTJ Qac Qa2 Qge Qaw QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA.
Import Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR QcTJ Qac Qa2 Qge QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QzA QWA QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI Qcxl Qcxj Qcxp QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QSb Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg QaI Qgk QaH QaX QczQ QbL.
Import byte.
Import Qll QDe QpG QpI Qdx Qaw QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qaa Qap QaG Qac QJ Qab QY QN QG QFj QH8 Qag QcK Qxd Qaf QE6 QjJ Qkm.
Import SiteTracker QoQ QiX QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdI Qaf QJ QN Qak QAM Qa2i QdbW Qj9 QjF Qaci Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR QcTJ Qac Qa2 Qge Qcy Qb6 Qaw QeW QzA QcTN QcoR QcyL QaX QGP.
Import QcTQ QcJ IRBackCapBuilderShift QLq QczQ Q3W Qof.
Import QdbX QetI QecW QetM QetO Qetu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Theorem Ymrc:covered_starts(fun _ _ s0 k=>fst(evaluate(QG.entry_call,set_clock k s0))<>Some panSem.Error).
Proof.
intros input Gas out events Beh Cover Req Payload Raw Len ctxt s0 k res t Decls D Run Good.
rewrite Run;cbn[fst];intros ->;exact Good.
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yae sys ->reached Yae sys Ycj x ->reached Ycj x YfO entry ->Yj entry=Yj x ->pairs_ok YfO entry).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei(Yab _ _ YmrS Ymrc))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yas _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(start_pairs entry(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(Ykim 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yas _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMq panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(YiC _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiQN input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiP u m ->Yfue u).
{ intros child m Ac Hm Busy;unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(YmrN input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjRM _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(YlrI start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(YmrV input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YRZ input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yl p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yl;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yl u q i=Yl x q i)by(intros;unfold Yl;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(YmrP input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yl v ev' i=Yl x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yl;apply Kept;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yl x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybw in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qeu0.
Module Qeu1.
  Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QG Qak QgW QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QfF Qgk Qap.
Import Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qat Qby QN QT QJ QG QaX QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ QG QaT Qab QNI QYN Qb1F QlT Qxd QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import panLang.
Import QiB QbX QaM QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QfF Qgk Qck.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG.
Import asm.
Import QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qck.
Import Qby QN QT QJ QG QaX QaT Qab Qat QtT QfF Qgk Qas.
Import ffi.
Import QaX QaT.
Import Qab Qat.
Import QKL QNI.
Import Qas.
Import Qck QaH Qak QiB QbX QaM QN QT QJ QG Qb1H QcD7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qck.
Import extra.
Import option.
Import list.
Import Qgk.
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
Import Qt5 Qr5 QG Qab Qh5 Qas QN QT QaX QkY QJ.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QZg QGP.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP QdxU Qcl.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP QdxU Qcl QWA QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg Qcxl Qcxj Qcxp QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QSb Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg Qgk QaH QaX.
Import byte.
Import Qll QDe QpG QpI Qdx QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qap QJ Qab QN QG QFj QH8 QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QAM Qa2i QdbW QjF Qaci.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP.
Import QcTQ QcJ IRBackCapBuilderShift QLq.
Import QdbX QetI QetM QetO Qetu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Import Qeu0.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yae sys ->reached Yae sys Ycj s ->reached Ycj s YfO en ->Yj en=Yj s ->pairs_ok YfO en).
Proof.
refine(YRr 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(Yvq 3 _ _ _ _ H1)(Yvq 3 _ _ _ _ H2)(Yvq 3 _ _ _ _ H3)Same(raised 3 e)(Yvq 3 _ _ _ _ Re)).
Qed.
End Qeu1.
Module Qeu2.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qbjn QY Qby Qup Qmv Qwr QJs Qab QT QQ QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb QT Qcs Qap QQ QJ QcQa QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG Qaw QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qnu Qap QG Qa9 Qat QbaY QY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QQ QJ Qab Q9o QN QG Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Import Qcp2 QbAp QaN QaQ Qap QRk Q3y QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import QrC Qcl Qcn QcR Qej Qfl Qsu QN QT QJ QQ QjX Qao Qay QY QbX Qcy Qaw Qb6 QeW QhQ QsG QbL Q8e SiteTracker FrameIterationWork Qb7.
Import QbF.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QG QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork QHg.
Import Qcz Qcg.
Import ListNotations.
Import QJL Qa2 QrC QjX.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Open Scope N_scope.
  Definition Ymrd {F}(start:state 64 F):Prop:=forall head u,reached QG.entry_call start driver head ->Yl3 head ->clock head<>0 ->evaluate(YR,dec_clock(Ydf head))=(None,u) ->~Ym1 u.
Theorem Ymre:covered_starts(fun _ _ s0 k=>Ymrd(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 3 _ Ycn)(Yi9 3 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock(k+3)s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
assert(Eq:set_clock(k+3)s0=Ycw 3(set_clock k s0))by reflexivity.
set(late:=set_clock(k+3)s0)in*.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
pose proof(proj1(proj2 Above0))as Heads1.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YM1 late(0+1))by(intros q Late R;exact(YGG input ctxt s0(k+3) (0+1)D(YiC _ _ Setters) (proj1(Ym0 late 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
intros head u At Done Nz Run Active.
pose proof(Yg3 3 _ _ _ _ At)as Hd;rewrite<-Eq in Hd.
pose proof(YHf 3 _ _ _ _ Run ltac:(discriminate))as Run3.
assert(Dec:Ycw 3(dec_clock(Ydf head))=dec_clock(Ydf(Ycw 3 head))).
{ change(set_clock((clock head-1)+3)(Ydf head)=set_clock((clock head+3)-1)(Ydf head)).
replace((clock head-1)+3)with((clock head+3)-1)by(clear -Nz;lia);reflexivity. }
rewrite Dec in Run3.
assert(First:Yam Yap(Ydf(Ycw 3 head))=true).
{ unfold Yam;change(eval(Ydf(Ycw 3 head))Yap)with(Some(ValWord(n2w 1:word 64)));cbn.
destruct(clock head+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|vm_compute;reflexivity]. }
pose proof(Qbp.prefix_next _ _ _(Qbp.prefix_entry(Ycw 3 head))First Run3)as Px.
assert(On:Yam Yap(Ycw 3 u)=true).
{ destruct Active as(w&G&W);unfold Yam;change(eval(Ycw 3 u)Yap)with(eval u Yap);rewrite G.
unfold ValWord;cbv beta iota;destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|].
change(clock(Ycw 3 u))with(clock u+3);destruct(clock u+3=?0)eqn:Z;[apply N.eqb_eq in Z;lia|reflexivity]. }
assert(Late:2<=clock(Ycw 3 u))by(change(2<=clock u+3);lia).
pose proof(Yj41 input ctxt s0(k+3)0(Ycw 3 head) (Ycw 3 u)D U1 P1 Roots1 Heads1 Hd Done Px On ltac:(lia))as(_&Same).
pose proof(evaluate_clock _ _ _ _ Run)as Less;change(clock u<=clock head-1)in Less.
apply(f_equal(@clock _ _))in Same;change(clock u+3=clock head+3)in Same;lia.
Qed.
  Definition Ymrf terminal:=2+(1+((8+terminal)+2)).
Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem Ymrg root x:Ymrd start ->reached QG.entry_call start root x ->Ybt rate root x YR terminal ->forall head,reached root x driver head ->mapped head ->has_heap head ->Yl3 head ->YdR rate head driver(Ymrf terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yce(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yce _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(YdR rate(Ydf head)Yce(8+terminal)).
assert(Site:reached root x Yce(Ydf head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Ydf head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~Ym1 y ->has_heap y ->evaluate(Yce,y)=(r,t) ->source_work YA Yce y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(Ykes y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:Ym1 s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
pose proof On as(v&G&NZ).
unfold Yce in E,W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA YR(dec_clock s))as[j J].
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaO,J in W;change(YA(While Yap YR))with 4 in W.
destruct(Yaz YA Yce u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai2 _ _ _ B)].
change(While Yap YR)with Yce in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End Qeu2.
Module Qeu3.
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
Import QU QT Qao QQ QN Qbx Qbn QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import panSem panProps.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 Qbx QGO QFy Qhc QGt Qbn QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl Qyl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf.
Import Qbe QT QN QQ Qao Qay Qa7 Qum QbM.
Import QU.
Import Qcz Qds Qfo Qcg QF2 Qnv QdNq QeoR QpU QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ Qbx.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QU QeG Qa3 QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QN QEG QE7 QGh QaH Qao Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ Qdx Qcz Qcg QHI QIO QrP QsJ.
Import QrP QsJ Qnv QGP QKa QeW QKA QdjX.
Import QKB Qt1 QmX Qhc QmY.
Import Base.
Import Qbn Qao QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY QmX QnR Qrl Qqj.
Import Lia List.
Import Qds Qbn QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QzV QiA QlQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=Ydc f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=Ydc f(strlit "alloc")||Ydc f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAF.YAL evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAF.YwT evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAF.YAL evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(Yc8 f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAF.YAL evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(Yc8 f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAF.YwT evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(Yc8 f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAF.YwT evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAF.YAL evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAF.YwT evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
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
Lemma eats_seq p q b:still p=true ->Qcg.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);pose proof(Yl4E p s u _ St L S)as X;discriminate X.
- destruct(YdS p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YI _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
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
match type of B with evaluate(_,?en)=_=>destruct(YTL en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);destruct(Q en y o Ie(YI _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:Qcg.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YdS p s t r Ok M H E(YGi r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yh guestFn_htab_grow)32.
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
Definition grow_flat:N:=Eval vm_compute in match YaI YoX(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Yb1 F YA(Yh guestFn_htab_grow)grow_flat.
Proof. refine(Ykdc YoX "htab_grow" _ _ YHQ _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):Ybs QeoR.lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(Yc8 m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=QeoR.lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End Qeu3.
Module Qeu4.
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
Import List.
Import QQ QJ Qcg QeC Qfo QLI QeoR QiA QlQ Qeu3 Qdjm Qpk.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdVR QdXh QnT.
Definition reef_rows:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition reef_loops:=Y9e(fun _ _ _=>None).
Definition rollback_rows:=YfW QeoR.lean_rate reef_rows reef_loops[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition rollback_quote p:=awalk QeoR.lean_rate reef_rows reef_loops[]rollback_rows 200[]p.
Definition pass_fee:=Eval vm_compute in match rollback_quote journal_body with Some n=>n|None=>0 end.
Print pass_fee.
Lemma quote_checked:awalk QeoR.lean_rate reef_rows reef_loops[]rollback_rows 200[]journal_body=Some pass_fee.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma reef_valid:holds root start reef_rows.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YlX _ _ _ _ _ _(Yl5c F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma loops_valid:YAs root start reef_loops.
Proof. apply YkUi,Yl48;intros l e q n Q;discriminate. Qed.
Lemma rollback_valid:List.Forall(Ybs QeoR.lean_rate root start)rollback_rows.
Proof.
unfold rollback_rows;apply YG9;[exact reef_valid|exact loops_valid|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque rollback_rows journal_body awalk pass_fee reef_rows reef_loops.
Lemma rollback_alive s:reached root start journal_body s ->mapped s ->has_heap s ->Ycl QeoR.lean_rate s journal_body pass_fee.
Proof.
intros R M H;refine(YkZe QeoR.lean_rate reef_rows reef_loops[]rollback_rows root start reef_valid loops_valid(List.Forall_nil _)rollback_valid 200%nat journal_body[]pass_fee s quote_checked R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End Qeu4.
Module Qeu5.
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
Import Qab QaZp QaM QaX QaQ Qx2 Qat QaCs.
Import QN QT QJ Qem QeN Qso Qwq QsZ QPV QdJH Qfl.
Import QbY QdJG QdJI Qhj Qa8 FrameIterationWork QG.
Import QU QcL QQ QnT Qb0F QaE Qazk Qazl Qb0D ProtectedGlobal QbM.
Import Q49 QdLB Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeoR QiA QdXh Qeu4.
Import Lia.
Local Opaque restore_pass pass_fee.
Theorem reef_loop {F} root(start s:state 64 F):reached root start YAu s ->mapped s ->has_heap s ->YdR QeoR.lean_rate s YAu(restore_pass+4+(4+pass_fee)*Yx0 s).
Proof.
intros At M Hp.
refine(paid_early_exit QeoR.lean_rate root start journal_guard journal_body(fun st n=>n=Yx0 st)pass_fee restore_pass _ _ _(Yx0 s)s At M Hp eq_refl).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(rollback_alive root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(YiM journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<Yx0 st).
{ destruct(Yapn st v Guard Nz)as(snap&len&S&L&Less);unfold Yx0,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiM journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yx0 u);split;[exact(Yapo(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition loop_fee:=restore_pass+4+(4+pass_fee)*YbQ.
Definition reef_fee:=Eval vm_compute in 1+(loop_fee+2).
Print reef_fee.
Theorem reef_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->Ybt QeoR.lean_rate QG.entry_call start(Yh guestFn_state_restore)reef_fee.
Proof.
intros start Decl M.
change(Ybt QeoR.lean_rate QG.entry_call start(Seq YAu(panLang.Return(Const(n2w 0)))) (1+(loop_fee+2))).
apply paid_seq.
2:{ apply Yri;[vm_compute;reflexivity|].
intros x r t k _;refine(@YdY F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeZy before initial Decl)as(Count&Cap).
destruct(YeZt start(proj1 M)Count)with(p:=YAu)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(Year start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(Yeaj start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(reef_loop _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold loop_fee;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End Qeu5.
Module Qeu6.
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
Import Qat Qa9 QaQ Qfk QaM QJ Qab Qak QvP Qh5.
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
Import Qsj QlT Qyj Qaw QGg QFF QSB QvG.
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
Import QG QN QaM QcJ Qak QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QG QN QJ QaT Qat Qas Qab ProtectedGlobal Qaw QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej Qcy Qb6 QdPa QdOu QdOv QdOt QdOy QdpI Qcg Qff QdPO Qjq Qfl QdPV Qak QbY QFv QdPb QdSd QdW4 QdW5 QdWn QdWp Qvu QdWx QCZ QdWz Qdz9 QrC QdXD QdWB QKA QrL Qsp QdVh QenY QeoK Qdpt QdqD QdqF QdqS QeoQ Qdqe Qdqf Qdqj QesZ.
Import QdVh QetC Qesb Qdqs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qcy Qb6 QdJZ Qcn.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Import QenY.
Definition frame_input:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yae sys ->Ybt 485000000000 Yae sys(Yh guestFn_run_frames)joint_frames_total)).
Section FromFrames.
Hypothesis Low:frame_input.
Theorem tx_frame_seed:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall sys,reached QG.entry_call start Yae sys ->Ybt band_tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total) /\ Ybt band_tx_rate QG.entry_call start(Yh guestFn_set_delegation)Qeo4.capped_flat).
Proof.
intros A C;refine(Ya8 _ _ _(Yab _ _ Low(Qeo4.capped_delegation(YkhS(Ykgz(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R&D);split.
2:{ intros u At M H;refine(YGH 485000000000 band_tx_rate u _ _ _ _ M H(D u At M H));vm_compute;[discriminate|reflexivity]. }
intros sys Root s Re M H.
refine(YGH 485000000000 band_tx_rate s _ _ _ _ M H(R sys Root s Re M H));vm_compute;[discriminate|reflexivity].
Qed.
Theorem warm_tx_paid:YjL YFC YE1 ->YK2 ->Yyx both_rate YdC both_iteration_flat.
Proof.
intros G Bl;assert(D:Yksu)by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _ Ye5 QetB.Ymqz)Ycn)YlcU) (YlcN Ycn Yei))(Yab _ _(Ykry G Bl)(Yab _ _(Yab _ _ covered_row_counts Qdq4.Ylbr)(Yab _ _(Yab _ _ covered_receipt(Yab _ _ QdXh.state_restore_covered(Yab _ _ QeoS.Ymja(Yab _ _ Qetz.Ymrb Qeu1.transaction_pairs))))(Yab _ _(transaction_merge_work Ycn Yei)(Yab _ _(QesZ.low_heap_delta band_tx_rate ltac:(vm_compute;discriminate))(Yab _ _(Yab _ _(transaction_merge_delta Ycn Yei)D)(Yab _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(((((Setup&Inputs) &Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yaa _ _ _ Setup)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
refine(both_iteration_paid _ Inputs L _).
intros x Rx Mx Hx;refine(YldC credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(Ymq4 _ M B U P) (fun x R=>YkV9 _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo Quick Merge Frames Sweep x Rx Mx Hx(Destroy x Rx) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(Ycw 1 z)(Yg3 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(Ycw 1 z)(Yg3 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
Print warm_tx_bound.
End FromFrames.
End Qeu6.
Module Qeu7.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qlc QbY QaF1 QiF Qao Qab Qai Qlv.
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
Import QN QT QG QQ QJ Qai Qem Qgc QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdqv QdJa Qdqr Qer5 QdtJ QdtU QdtO.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlgH start s ->I s 400000000) /\ (forall s t fuel,YlgH start s ->I s fuel ->reached QG.entry_call start YdC(dec_clock s) ->evaluate(YdC,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8171+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC flat -> (forall s u,reached QG.entry_call start YdC s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->YdR C s YdC(fixed+rate*u)) ->live_debits start debit ->Ybt C QG.entry_call start Yeb(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(Ylg8 C QG.entry_call start tx_guard YdC(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YD6 YdC eq_refl _ _ Step).
- pose proof(YlgQ _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YA(While tx_guard YdC))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YA(While tx_guard YdC))with 4 in X.
destruct(YldI input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8171).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28744);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qeu7.
Module Qeu8.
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
Import QN QT QQ QaQ QJ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qab.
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
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn QMv QdJG QdJH QcR Qfl QaP QbM Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdtJ Qeu7 Qcl Qcn QcR Qaw Qcy Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdC s ->evaluate(YdC,s)=(None,t) ->mapped s ->has_heap s ->YdR C s YdC b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)YdC flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)Yeb(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdC,s)=(None,t))D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qeu8.
Module Qeu9.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdjc.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YdF(YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qeu9.
Module QeuA.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qoq Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn Qsa QdNq QsT QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QdjY.
Import QpU Qdjc.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Lemma leaf_given {F} root(start:state 64 F):YaW root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YaW root start)trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(YPk root start trie_given(YBM trie_given)(strlit "ws_account_leaf") (YMa root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(YaW root start)extras ->Yb2 lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yhp root start fast_extras(fast_rows root start)) (YiE root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qeu9 Qeef.
Theorem quick_given quick_price(checked:YdF(YhY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges)quick_price=true):YkR Yfd ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _ G(Yab _ _ YwR QdjZ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YaW YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(Ykjl YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60;71;93]live_ranges quick_price Gm _(YdT _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Yla;[exact(Yhp _ _ _ Gm)|apply YiE|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QeuA.
Module QeuB.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ Qzy.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QrU QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdjc.
Local Opaque grow YhY YbL known Yel.
Import QI1 QeuA.
Import ListNotations.
Definition better:=(strlit "decode_account_from_leaf",QdZG.leaf_cost)::List.app Yj0[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",QdYY.leaf_steps)].
Definition better_fee:=Eval vm_compute in match grow lean_rate(known(YbL better)sharp_rows)Yea 100%nat[] (Yh guestFn_ws_get_account_optional)with Some n=>n|None=>0 end.
Print better_fee.
Lemma better_ok:grow lean_rate(known(YbL better)sharp_rows)Yea 100%nat[] (Yh guestFn_ws_get_account_optional)=Some better_fee.
Proof. vm_cast_no_check(eq_refl(Some better_fee)). Qed.
Lemma better_entry {F} root(start:state 64 F):List.Forall(YaW root start)extras ->Yb2 lean_rate root start(strlit "ws_get_account_optional",([top],better_fee)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
assert(B:List.Forall(YaW root start)better).
{ unfold extras in G;apply List.Forall_app in G as[M0 E0].
unfold better;constructor.
{ refine(YdK _ _ "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(QdZG.account_price(F:=F))));vm_compute;reflexivity. }
apply List.Forall_app;split;[exact M0|].
constructor;[exact(List.Forall_inv E0)|]. constructor;[|constructor].
refine(YdK root start "ws_account_leaf" _ QdYY.leaf_steps _(Ydr _ _ _ _(QdYY.YRQ F)));vm_compute;reflexivity. }
exact(grow_ok lean_rate _ _ root start(Yhp root start better B) (YiE root start)100%nat _[]_ s better_ok R M H(knows_none F s)).
Qed.
End QeuB.
Module QeuC.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ Qzy.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdjc.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=Yel lean_rate(known(YbL extras)sharp_rows)Yea 200 base_names[(strlit "htab_set",([top;top;top],QdVR.YJ9));(strlit "get_code",([top;top],QdjL.code_price));(strlit "ws_get_account_optional",([top],QeuB.better_fee))].
Definition base_walk:=walk lean_rate(known(YbL extras)sharp_rows)Yea base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QedQ.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QedQ.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QedQ.code_steps+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in QedQ.Yltu+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(YbL extras)sharp_rows)Yea auth_rates 200[].
Import Qcg QdpS QjS.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk QedQ.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QedQ.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QDY.Yrk YP7 QedQ.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaI YP7(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End QeuC.
Module QeuD.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM QY.
Open Scope N_scope.
Import QJ QY Qzy.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn QrU QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdjc.
Local Opaque grow YhY YbL known Yel.
Import QI1 QeuA.
Import ListNotations.
Import Qcg Qjq QrL QdUH QdpS QdYU QdpR Qxm QjS QeuC Qeng Qenh Qent Qenu.
  Local Opaque capped_rate.
Definition capped_flat:N:=Eval vm_compute in match capped_rate auth_walk auth_byte YP7 YmiN with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:YdF(capped_rate auth_walk auth_byte YP7 YmiN)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Theorem capped_delegation:Ykgy ->covered_starts(fun _ _ s0 k=>Ybt auth_byte QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)capped_flat).
Proof.
pose proof capped_checked as Q;intro O;refine(Ya8 _ _ _(Yab _ _ Ymj8(Yab _ _ O Yl4O)));intros input ctxt s0 k(Count&G&Clear)s At.
assert(Gm:List.Forall(YaW(Yh guestFn_set_delegation)s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(YaW(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:Yhi(Yh guestFn_set_delegation)s(YaI YP7)).
{ refine(QjS.put_given _ _ _(strlit "recover_authority",YlAy) (YkeB _ _ _(YDH(Yh guestFn_set_delegation)s Yj0 Gm))_).
refine(YdK _ _ "recover_authority" _ _ _(Ydr _ _ _ _(Ylaj _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(Yb2 lean_rate(Yh guestFn_set_delegation)s)base_rates).
{ unfold base_rates;apply Yla;[exact(Yhp _ _ _ Ge)|apply YiE|].
constructor.
- intros ps body sh D sx vs Re M H _ _ _.
assert(E:body=Yh guestFn_htab_set)by exact(f_equal body_of(eq_trans(eq_sym D)QdXh.set_declared)). subst body.
exact(Yri lean_rate _ _(Yh guestFn_htab_set)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _(QdVR.YWs _))sx Re M H).
- constructor;[|constructor;[exact(QeuB.better_entry _ _ Ge)|constructor]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri lean_rate _ _(Yh guestFn_get_code)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _ QdjL.code_budget)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Ybt lean_rate(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(Qhf.walk_ok lean_rate _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rb 200%nat p[]n z W Re M H(QeC.knows_none _ z)). }
assert(Rs:List.Forall(Yb2 lean_rate(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QedQ.Yltw lean_rate _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QedQ.Yltx lean_rate _ _ account_price _ _ _(QDY.YTh _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
refine(capped_rate_ok auth_walk(Yh guestFn_set_delegation)s auth_byte YP7 YmiN _ _ _ _(YdT _ _ Q)s(reached_root _ _)).
- exact Env.
- intros p n W z Re M H;unfold auth_walk in W;exact(Qhf.walk_ok lean_rate _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rs 200%nat p[]n z W Re M H(QeC.knows_none _ z)).
- intros z w Rz Rd;exact(Count z w(reached_trans _ _ _ _ _ _ At Rz)Rd).
Qed.
End QeuD.
Module QeuE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qa1 Qam QkO QbX QcL QZ QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QA9 QdI QgH Qab QC2 QaMd QJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qam Qa1 QT QJ Qab QN Qdl.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QZ QT Qab QN.
Import Qam SiteTracker QjJ Qav Qkm Qaq QdI QJ Qa7 QuF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm Qaq QJ Qaf.
Import byte.
Import Qll QDe QpG QpI Qdx Qav QdI QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qap QJ Qab QN QG Qoj QFj QH8 Qca QcK Qxd Qaf Qaq QjJ Qkm Qam.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QhE.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QdI Qaf Qaq QJ QN QAM Qa2i Qaci.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qa1 Qam QkO QbX QcL QZ QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QA9 QdI QgH Qab QC2 QJ.
Import Qdkp Q3g QcO QjX QuF QAM SiteTracker.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Definition Ymrh(p:prog 64):bool:=match p with panLang.Return(panLang.Const w)=>bool_decide(w=n2w 1)|_=>false end.
  Fixpoint gives f(p:prog 64):bool:=negb(hasc f p) ||match p with|Seq a b=>negb(hasc f a) &&gives f b||negb(hasc f b) &&(gives f a||falls_through a&&Ymrh b) |If _ a b=>gives f a&&gives f b|Dec _ _ _ q=>gives f q|DecCall _ _ g _ q=>negb(bool_decide(g=f)) &&gives f q|_=>false end.
Definition Ymri(r:option(result 64)):Prop:=match r with None=>False|Some(panSem.Return v)=>v=ValWord(n2w 1)|_=>True end.
Lemma Ymrj p:Ymrh p=true ->forall {F}(s t:state 64 F)r,evaluate(p,s)=(r,t) ->Ymri r.
Proof.
intros O F s t r E;destruct p;try discriminate O;cbn[Ymrh]in O;destruct e;try discriminate O;apply bool_decide_spec in O;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as<- _;[reflexivity|exact Logic.I].
Qed.
Theorem Ymrk f p:gives f p=true ->forall {F}(s t x:state 64 F)c args r,lreach p s c x ->YJ c f args ->evaluate(p,s)=(r,t) ->Ymri r.
Proof.
induction p;intros Ok F sa ta xa ca aa rr L Here E; (cbn[gives]in Ok;lazymatch type of L with lreach ?q _ _ _=>destruct(hasc f q)eqn:Has end;[cbn[negb orb]in Ok|exfalso;exact(Yfj _ _ _ _ _ _ L Here Has)]);try discriminate Ok;destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(q&u&Step&In)].
 
- contradiction Here.
- inversion Step;subst;clear Step.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
lazymatch goal with V:eval ?z _=Some ?v|- _=>rewrite V in E end.
rewrite(proj2(bool_decide_spec _))in E by(symmetry;reflexivity||reflexivity).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
 
- contradiction Here.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
apply orb_true_iff in Ok as[Ok|Ok];apply andb_true_iff in Ok as[O1 O2];apply negb_true_iff in O1.
+inversion Step;subst;[no_such|].
lazymatch goal with V:evaluate(_,_)=(None,_) |- _=>rewrite V in E end.
exact(IHp2 O2 _ _ _ _ _ _ _ In Here E).
+inversion Step;subst;[|no_such].
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end.
apply orb_true_iff in O2 as[O2|O2].
*pose proof(IHp1 O2 _ _ _ _ _ _ _ In Here Run)as Q;destruct r1 as[r1|];[injection E as<- <-;exact Q|contradiction Q].
*apply andb_true_iff in O2 as[O2 O3];pose proof(YiM _ O2 _ _ _ Run)as Q.
destruct r1 as[r1|];[injection E as<- <-;destruct r1;try exact Logic.I;contradiction Q|exact(Ymrj _ O3 _ _ _ E)].
 
- contradiction Here.
- apply andb_true_iff in Ok as[O1 O2].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
inversion Step;subst;lazymatch goal with V:eval ?s1 _=Some _|- _=>rewrite V in E end.
cbv beta iota delta[ValWord]in E;destruct(negb _);[exact(IHp1 O1 _ _ _ _ _ _ _ In Here E)|exact(IHp2 O2 _ _ _ _ _ _ _ In Here E)].
 
- cbn[YJ]in Here;destruct Here as[-> ->];rewrite(proj2(bool_decide_spec _)eq_refl)in Ok;discriminate Ok.
- inversion Step;subst;clear Step;apply andb_true_iff in Ok as[_ Ok].
lazymatch goal with B1:evaluate(_,_)=(Some(panSem.Return ?v),_),En1:entry_call _ ?g _ _ _ _|- _=>destruct En1 as(vs&Args&Look&Tick);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look in E;rewrite ?fix_clock_evaluate in E;rewrite(proj2(N.eqb_neq _ _)Tick)in E;rewrite B1 in E end.
cbn in E;rewrite ?(proj2(bool_decide_spec _)eq_refl)in E.
repeat(destruct(bool_decide _)in E;[|injection E as<- <-;exact Logic.I]).
lazymatch type of E with context[evaluate ?a]=>destruct(evaluate a)as[r1 t1]eqn:Run end;injection E as<- <-.
exact(IHp Ok _ _ _ _ _ _ _ In Here Run).
Qed.
Example prologue_gives:gives(strlit "run_precompile")prologue=true.
Proof. vm_compute;reflexivity. Qed.
  Local Abbreviation YfO:=(Yh guestFn_frame_start).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Definition Ymrl(p:prog 64):bool:=match p with Seq(If(Cmp _(Var Local i)_)_ _)_=>bool_decide(i=strlit "idx") &&hasc(strlit "pre_ecrecover")p|_=>false end.
Definition Ymrm:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition no_run f:=negb(in_list Ymrm f).
Example run_closed:forallb(YaD Ymrl no_run)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example start_single:Ymrl run_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma to_run names root {F}(s u:state 64 F):code s=Yi ->excludes_site Ymrl(fun f=>named names f||no_run f)root=true ->reached root s run_body u ->exists f c x args b ls rt,named names f=true/\lreach root s c x/\YJ c f args/\QJ.entry_call x f args b ls rt/\reached b(set_locals ls(dec_clock x))run_body u.
Proof. intros C O R;exact(Yh9 Ymrl(named names)no_run run_closed root s _ u C O R start_single). Qed.
Lemma Ymrn a f:named[a]f=true ->f=a.
Proof. unfold named;cbn[existsb];intro N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;auto. Qed.
Definition opened {F}(s:state 64 F):=set_var(strlit "done")(ValWord(n2w 0))(set_var(strlit "err")(ValWord(n2w 0))s).
Theorem Ymro {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->exists(entry z before last:state 64 F),Yj entry=Yj s/\code entry=Yi/\ (exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))) /\ ((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v/\Yj before=Yj z) \/ (exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\ FLOOKUP(locals handler)(strlit "err")=Some err/\Yj handler=Yj z/\code handler=Yi/\evaluate(Y4w,handler)=(None,before))) /\ evaluate(Y8V,before)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err&z1&V&B1& ->);injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done&last&V&B2& ->);injection V as<-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_&&_)%bool eqn:Sh in B2;[|discriminate B2].
destruct(clock _=?0)eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
assert(Inside:exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\entry=set_locals ls(dec_clock(opened s))).
{ do 2 eexists;split;[exists[];split;[reflexivity|split;[unfold lookup_code;change(code(opened s))with(code s);rewrite C,Fn;rewrite Sh;reflexivity|exact Tick]]|reflexivity]. }
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] =>destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y4w in B2 end.
destruct(evaluate(Y4w,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as ->_;exact(False_rect _(YiM Y4w eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Theorem Ymrp {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YVK t \/exists en z,(exists ls rt,QJ.entry_call(opened s)(strlit "frame_prologue")[]prologue ls rt/\en=set_locals ls(dec_clock(opened s))) /\ Yj en=Yj s/\ evaluate(prologue,en)=(Some(panSem.Return(ValWord(n2w 0))),z) /\Yj t=Yj z.
Proof.
intros C E;destruct(Ymro _ _ _ C E)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
destruct(YfA6 before last ret Tail)as[Stop|(Done&SameTail)].
- left;change(YVK(Yj t));rewrite End;exact Stop.
- destruct Path as[(v&B&Local&Same)|(err&handler&B&Loc&H&Ch&Catch)].
+right;rewrite Done in Local;injection Local as<-;exists en,z;exact(conj Inside(conj Entry(conj B(eq_trans End(eq_trans SameTail Same))))).
+left;destruct(Yiv handler before err Ch Loc Catch)as(word&ls&u&rv&_&_&Hand&Res).
change(YVK(Yj t));rewrite End,SameTail,Res;exact(Yahn _ _ _ Hand).
Qed.
Lemma Ymrq {F}(s x:state 64 F)c args:lreach(Yh guestFn_frame_start)s c x ->YJ c(strlit "frame_prologue")args ->x=opened s/\args=[].
Proof.
intros L Here;cbn[Yh guestFn_frame_start body]in L.
destruct(Ymr _ _ _ _ _ _ _ L)as[(-> &_)|(v&Ev&_&L1)];[contradiction Here|].
destruct(Ymr _ _ _ _ _ _ _ L1)as[(-> &_)|(v1&Ev1&_&L2)];[contradiction Here|].
destruct(YdW _ _ _ _ _ L2)as[(-> &_)|[In|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(YSR _ _ _ _ In)as[(-> & ->)|(a&y&Down&Later)].
- cbn[eval]in Ev,Ev1;injection Ev as<-;injection Ev1 as<-;split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(Yfj _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
Theorem Ymrr {F}(s t u:state 64 F)ret:code s=Yi ->reached YfO s run_body u ->evaluate(YfO,s)=(Some(panSem.Return ret),t) ->YVK t.
Proof.
intros C R E;destruct(Ymrp s t ret C E)as[Stop|(en&z& (l0&r0&Ent& ->) &Same&Run&_)];[exact Stop|exfalso].
destruct(to_run[strlit "frame_prologue"]YfO s u C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymrn in N;subst f.
pose proof(YN _ _ C _ _(Y8 _ _ _ _ L))as Cx.
assert(b=prologue)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
destruct(Ymrq _ _ _ _ L Here)as(-> & ->).
assert(l0=ls)as ->.
{ destruct Ent as(v1&A1&K1&_),En as(v2&A2&K2&_);rewrite A1 in A2;injection A2 as<-;rewrite K1 in K2;injection K2 as<- _;reflexivity. }
destruct(to_run[strlit "run_precompile"]prologue _ u(Cx:code(set_locals ls(dec_clock(opened s)))=Yi)ltac:(vm_compute;reflexivity)In)as(f&c2&x2&a2&b2&l2&r2&N&L2&Here2&_&_).
apply Ymrn in N;subst f.
pose proof(Ymrk _ _ prologue_gives _ _ _ _ _ _ L2 Here2 Run)as Bad;cbn[Ymri]in Bad;injection Bad as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Lemma Ymrs {F}(s:state 64 F):YVK s ->Yl3 s.
Proof.
unfold YVK,Yl3,Ybc,YfP,Yl;cbn[eval extra.OPT_MMAP].
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| |]|]eqn:R;try discriminate.
intro E;exists rec;split;[reflexivity|].
cbn in E;destruct(classical_dec _)in E;[|discriminate E].
destruct(memory s _)as[w]eqn:M in E;injection E as ->;first[exact M|rewrite<-M;f_equal;unfold word_add;reflexivity].
Qed.
End QeuE.
Module QeuF.
Import byte.
Import Qaj Qll QDe QpG QpI Qdx Qav QaW QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qap QQ QJ Qab QY QN QG Qoj QFj QH8 Qca QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QhE.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj QJ QN QAM Qa2i Qaci Qbs QbN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ Qaj.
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
Import Qat Qa9 QZ QaQ QaM QY QJ Qab QQ QvP Qh5.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj QFF QaW QSB QvG QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QZ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QtW QeW.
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
Import Qby QaQ QdO QG QaT Qat Qas QZ Qab ProtectedGlobal Qaj QaM QFu QET Qh5 SiteTracker QbX Qda Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J QaA Qavb Qavn Qa9 QhA Qdc QbN Qbs QhI QfS QWx QiZ QcGX Qs9 QaP.
Import Qav QaX QWA QPM Qb1J QaW QdOu QdOv QdOt QdOy QdOx QjS Qfl QbY QdPb QdSd QT QQ QN QbM QJ QY QeQ Qcg Qff QdPO Qhj.
Import QdcF QdW5 QGP QdbW QdbX Qck QaH QfF QN QeoT.
Import panSem.
Import QeoU Qeu2 QeuE QjX SiteTracker QuF QAM Qa3 FrameIterationWork QdN9.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition skip_row:mlstring*N:=(strlit "run_precompile",0).
Definition lean_quote base seed:=match way_rows(Yjj(skip_row::base))seed[strlit "frame_prologue";strlit "frame_start"]with|Some l=>Ymjq(Yjj(skip_row::base))l start_call|None=>None end.
Definition tail_quote base n:=Ymjq(Yjj base) [(strlit "run_frames",n)]Yqq.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma most_some a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(Ymjw base seed) (tail_quote base(Ymrf terminal))) (plus(lean_quote base seed) (Ymjq(Yjj base)seed Yqq))).
  Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition driver_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition no_driver f:=negb(in_list driver_users f).
Example driver_closed:forallb(YaD driver_mark no_driver)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark no_driver p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma driver_once {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR driver_mark no_driver driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached Yqq u driver e ->Yx e=Yx u.
Proof.
intros C R;destruct(Yh9 driver_mark(named[strlit "run_frames"])no_driver driver_closed Yqq u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymrn in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(YdW _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qca.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(driver_once(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yx t=Yx s ->Yl3 s ->Yl3 t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yl in*;rewrite M,Gl;auto. Qed.
Theorem call_stops {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->Yl3 u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymrn in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=YfO)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(Ymrr _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(Ymrs z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YJX Ybh Yjj.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 ->Ybt C root x YR terminal ->reached root x Ycj s ->mapped s ->has_heap s ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) -> (forall en,reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdbW.pairs_ok(Yh guestFn_frame_start)en) ->split_quote base seed terminal=Some b ->YdR C s Ycj b.
Proof.
intros Top Once Dear Rs Ms Hs G R Pairs Qb.
pose proof(YBK root x base G)as E.
unfold split_quote in Qb;apply plus_some in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply plus_some in Q1 as(f&d&Qf&Qd& ->);apply plus_some in Q2 as(l&w&Ql&Qw& ->).
change Ycj with(Seq start_call Yqq)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->YdR C s(Seq start_call Yqq)n ->YdR C s(Seq start_call Yqq)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(Ymk3 C s start_call Yqq f d Ms Hs _ _).
+assert(Gs:List.Forall(YaW start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(QekC.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs Pairs u Hu)r t k). }
pose proof(YBK _ _ _ Gs)as Es.
unfold Ymjw in Qf;destruct(way_rows _ seed Ymjr)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(Ymjz C start_call s _ Ymjr Es seed l1(Ymk1 C _ _ _ _ _ As R)Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(YaW Yqq u)base)by exact(Ymk2 _ _ _ _ _ Au G).
refine(Ymk0 C Yqq u _[(strlit "run_frames",Ymrf terminal)]Yqq d(YBK _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Ywp C Yqq u[] (strlit "run_frames") (Ymrf terminal) (YktH _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(Ymrg C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(Ymk3 C s start_call Yqq l w Ms Hs _ _).
+assert(Gs:List.Forall(YaW start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YBK _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ymjz C start_call s _ _ Es seed l1(Ymk1 C _ _ _ _ _ As R)Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ymk0 C root x _ seed Yqq w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 ->Ybt C root x YR terminal ->panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(Ye1 p QG.entry_call) \/p q=false) ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) -> (forall p,reached root x preparation p ->YbZ preparation p(Yh guestFn_state_restore)QFh.YIf) -> (forall s en,reached root x Ycj s ->reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->QdbW.pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->Ymjy a b base seed=Some n ->Ybt C root x Ycq n.
Proof.
intros Top Once Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YBK root x base G)as E.
refine(Qdqf.deep_quote_ok Ymjo _ _ _(Ybh seed)400%nat C root x(YUx root x[] (Yjj base)E(List.Forall_nil _))E R _ Ycq n Q).
intros p Mk s Rs Ms Hs;destruct Ymjp as(S1&S2&N1&Y1);unfold Ymjo in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YaW preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(Ymk0 C preparation s _(Ymjs seed)preparation a(YBK _ _ _ Gs) (fun f ps p sh n D Q=>Ymk1 C _ _ _ _ _ Rs R f ps p sh n D(Ymjv seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End QeuF.
Module QeuG.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qbjn QY Qby Qup Qmv Qwr QJs Qab QT QQ QJ QcQb QcQa QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QcQa QN QG QaT.
Import words alignment.
Import QcQb QT Qcs Qap QQ QJ QcQa QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QaX QG QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qap QG Qa9 Qat QbaY QY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QQ QJ Qab Q9o QN QG Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Import Qcp2 QbAp QaN QaQ Qap QRk Q3y QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import Qfl QN QT QJ QQ QjX Qao Qay QY QbX QeW QsG Q8e SiteTracker FrameIterationWork Qb7.
Import QbF.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QG QT Qsx.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qww QAw Qao QJ QaP Qf0 Qiu Qa2 Qa3.
Import QaH Qay QbM QQ FrameIterationWork QHg.
Import Qcz Qcg.
Import ListNotations.
Import QJL Qa2 QjX.
Import Qeu2.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Section Once.
Context {F:Type}(rate terminal:N)(start:state 64 F).
Theorem Ymrt root x:Ymrd start ->reached QG.entry_call start root x ->(forall d,reached root x YR d ->Yl3 d ->mapped d ->has_heap d ->YdR rate d YR terminal) ->forall head,reached root x driver head ->mapped head ->has_heap head ->Yl3 head ->YdR rate head driver(Ymrf terminal).
Proof.
intros Once Top Dear head At M Heap Done.
refine(dec_at rate head(strlit "go")One(panLang.Const(n2w 1))_(Seq Yce(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Yce _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
change(YdR rate(Ydf head)Yce(8+terminal)).
assert(Site:reached root x Yce(Ydf head)).
{ eapply reached_child;[eapply reached_child;[exact At|eapply dec_run;reflexivity]|exact(seq_left_run _ _ _)]. }
set(s:=Ydf head)in*.
assert(Heaps:has_heap s)by exact Heap.
assert(Ms:mapped s)by exact M.
intros r t k E NT W.
assert(Idle:forall y h,~Ym1 y ->has_heap y ->evaluate(Yce,y)=(r,t) ->source_work YA Yce y=Some h ->h+owed rate r t<=4+rate*room y/\(resumes r=true ->has_heap t)).
{ intros y h Off Hx Ex Hw;pose proof(Ykes y Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end y r t Off Ex)as[(-> & ->)| ->]; [change(owed rate None y)with(rate*room y);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
assert(On:Ym1 s)by(exists(n2w 1);split;[reflexivity|intro Bad;vm_compute in Bad;discriminate Bad]).
pose proof On as(v&G&NZ).
unfold Yce in E,W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as<- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YR,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA YR(dec_clock s))as[j J].
assert(Inside:reached root x YR(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside(YdEA head(dec_clock s)eq_refl Done)Ms Heaps res u j B nt J)as(Full&Kept);change(room(dec_clock s))with(room s)in Full.
rewrite<-YaO,J in W;change(YA(While Yap YR))with 4 in W.
destruct(Yaz YA Yce u)as[h H].
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[apply same_some in W;subst k;injection E as<- <-;split;[lia|exact Kept]|contradiction nt;reflexivity|exfalso;exact(Yai2 _ _ _ B)].
change(While Yap YR)with Yce in E,W;rewrite H in W.
change(Some(4+(j+h))=Some k)in W;apply same_some in W;subst k.
pose proof(Once head u(reached_trans _ _ _ _ _ _ Top At)Done C B)as Off.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(Idle u h Off Hu E H)as(A&Ha);split;[lia|exact Ha].
Qed.
End Once.
End QeuG.
Module QeuH.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QGk QGl QDs Qas Qil QGL Qy3 QlZ QIC QID QIz QIK Qfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QT QHw QC1 QHr QJj Qap QQ Qw7 QJ Qab Qzi QY QN QG QD3 QFj QH8 QcK Qxd QCp QjJ Qkm.
Import SiteTracker QoQ Qsv Qzv QCi QbF.
Import QJC QJu QhE.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QAM Qa2i Qaci.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ.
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
Import Qat Qa9 QaQ QaM QY QJ Qab QQ QvP Qh5 QyK.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qti QmH QEL QRP QFF Qcrt QEQ QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QaM QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QtW QHx QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Qby QaQ QdO QG QaT Qat Qas Qab ProtectedGlobal QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J QdDl Qd9S QdDm QdPa QdOu QdOv QdOt QdOy QdOx QjS Qfl QdPV QbY QdPb QdSd QT QQ QN QbM QJ QY QeQ Qcg Qff QdPO Qhj Qao.
Import QdcF QdW5 QGP QdbW QdbX Qck QaH QfF QN.
Import panSem.
Import QeoU Qeu2 QeuE QjX SiteTracker QAM Qa3 FrameIterationWork QdN9.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import QeuF QeuG.
  Definition Ymru base seed:=match way_rows(Yjj base)seed Ymjr with Some l=>Ymjq(Yjj base)l start_call|None=>None end.
Definition system_quote base seed terminal:=plus(Some 1) (most(plus(Ymru base seed) (tail_quote base(Ymrf terminal))) (plus(lean_quote base seed) (Ymjq(Yjj base)seed Yqq))).
Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Section Launch.
Context {F:Type} (C:N).
Local Opaque exit_price YJX Ybh Yjj.
Theorem Ymrv base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 -> (forall d,reached root x YR d ->Yl3 d ->mapped d ->has_heap d ->YdR C d YR terminal) ->reached root x Ycj s ->mapped s ->has_heap s ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) ->system_quote base seed terminal=Some b ->YdR C s Ycj b.
Proof.
intros Top Once Dear Rs Ms Hs G R Qb.
pose proof(YBK root x base G)as E.
unfold system_quote in Qb;apply plus_some in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply plus_some in Q1 as(f&d&Qf&Qd& ->);apply plus_some in Q2 as(l&w&Ql&Qw& ->).
change Ycj with(Seq start_call Yqq)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->YdR C s(Seq start_call Yqq)n ->YdR C s(Seq start_call Yqq)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(Ymk3 C s start_call Yqq f d Ms Hs _ _).
+pose proof(Ymk2 _ _ _ _ _ As G)as Gs.
pose proof(YBK _ _ _ Gs)as Es.
unfold Ymru in Qf;destruct(way_rows _ seed Ymjr)as[l1|]eqn:Q3;[|discriminate Qf].
pose proof(Ymjz C start_call s _ Ymjr Es seed l1(Ymk1 C _ _ _ _ _ As R)Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(YaW Yqq u)base)by exact(Ymk2 _ _ _ _ _ Au G).
refine(Ymk0 C Yqq u _[(strlit "run_frames",Ymrf terminal)]Yqq d(YBK _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Ywp C Yqq u[] (strlit "run_frames") (Ymrf terminal) (YktH _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(Ymrt C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(Ymk3 C s start_call Yqq l w Ms Hs _ _).
+assert(Gs:List.Forall(YaW start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YBK _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ymjz C start_call s _ _ Es seed l1(Ymk1 C _ _ _ _ _ As R)Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ymk0 C root x _ seed Yqq w E R Qw u Au Mu Hu).
Qed.
End Launch.
  Section Spine.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint way_spine(d:nat) (p:prog 64):option outs:=match d with|O=>Some(Some charge,charge) |S i=>match p with|Seq a b=>lift2 YlJC(exit_quote plain prices rate a) (way_spine i b) |Dec _ _ _ b=>option_map(Y2J(YA p)) (way_spine i b) |DecCall _ _ f _ b=>match YkUu prices rate f with Some n=>option_map(Y2J(YA p+n)) (way_spine i b)|None=>None end|_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Theorem Ymrw d:forall p o,way_spine d p=Some o ->Ybt C root start(QeoV.stop_at d p)charge ->YFO C root start p o.
Proof.
induction d as[|i IH];intros p o Q Tail.
{ injection Q as<-;exact(YlJH C _ _ _ _ Tail). }
destruct p;cbn[way_spine]in Q;try discriminate Q;cbn[QeoV.stop_at]in Tail.
- destruct(way_spine i p)as[a|]eqn:Qa;[|discriminate Q];injection Q as<-;exact(YlJO C _ _ _ _ _ _ _(IH _ _ Qa Tail)).
- destruct(exit_quote _ _ _ p1)as[a|]eqn:Qa;[|discriminate Q];destruct(way_spine i p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJJ C _ _ _ _ _ _(YlJV plain prices rate C root start plain_ok prices_ok rate_ok _ _ Qa) (IH _ _ Qb Tail)).
- destruct(YkUu prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(way_spine i p)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(YlJP C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Qa) (IH _ _ Qb Tail)).
Qed.
End Spine.
Example launch_depth:QeoV.stop_at 10%nat Ycq=Ycj.
Proof. reflexivity. Qed.
Definition Ymrx base seed terminal:option N:=match system_quote base seed terminal with|Some b=>option_map worst(way_spine b(YJX[] (Yjj base)) (Yjj base) (Ybh seed)10%nat Ycq)|None=>None end.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YJX Ybh Yjj exit_quote system_quote.
Theorem Ymry base seed terminal n root start0(x:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 -> (forall d,reached root x YR d ->Yl3 d ->mapped d ->has_heap d ->YdR C d YR terminal) ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) ->Ymrx base seed terminal=Some n ->Ybt C root x Ycq n.
Proof.
intros Top Once Dear G R Q;unfold Ymrx in Q.
destruct(system_quote base seed terminal)as[b|]eqn:Qb;[|discriminate Q].
destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(YBK root x base G)as E.
refine(YlJG C root x Ycq o(Ymrw b _ _ _ C root x(YUx root x[] (Yjj base)E(List.Forall_nil _))E R 10%nat Ycq o Qo _)).
rewrite launch_depth;intros s Rs Ms Hs;exact(Ymrv C base seed terminal b start0 root x s Top Once Dear Rs Ms Hs G R Qb).
Qed.
End Row.
Check @Ymry.
End QeuH.
Module QeuI.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qcz QJ QvJ Qff.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import QAt Qhf Qoq Qcg QhT.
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
Import Qbe QT Qap QN QQ Qam Qao Qay QZ Qa7 Qum QbM QcO Qab.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qcz QJ QvJ Qff.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import QAt Qhf Qoq Qcg QhT QcO QsL Qfo Qtm QIm QH2 QDg QrL QIL QIH QrU QIM QIN QdjX.
Open Scope N_scope.
Import Qdjd QjX.
Local Opaque evaluate Yi guestAst source_work normal_quote_using YbL YaI Ybo walk known Yea.
Open Scope N_scope.
  Definition stop_guard:=match Yex with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition stop_arm:prog 64:=match Yex with If _ a _=>a|_=>panLang.Skip end.
Definition step_arm:prog 64:=match Yex with If _ _ b=>b|_=>panLang.Skip end.
Lemma step_shape:Yex=If stop_guard stop_arm step_arm/\stop_arm=Assign Local(strlit "done") (panLang.Const(n2w 1)) /\ stop_guard=panLang.Cmp NotEqual(Ybc(strlit "cur_cont")32) (panLang.Const(n2w 0)).
Proof. repeat split;reflexivity. Qed.
Lemma done_guard {F} (s:state 64 F)v:Yl3 s ->eval(YaZ s)stop_guard=Some v ->v=ValWord(n2w 1).
Proof.
intros(rec&Cur&Cell)V;rewrite(proj2(proj2 step_shape))in V.
assert(A:eval(YaZ s)(YfP(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdQ;exact Cur).
assert(Ld:forall w,eval(YaZ s)(Ybc(strlit "cur_cont")32)=Some w ->w=ValWord(n2w 1)).
{ intros w L;unfold Ybc in L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f]in L.
destruct(is_wf_shape _ _)in L;try discriminate L;destruct(classical_dec _)in L;try discriminate L.
injection L as<-;change(Val(Yl s rec 32)=ValWord(n2w 1));rewrite Cell;reflexivity. }
cbn[eval]in V;destruct(eval(YaZ s)(Ybc(strlit "cur_cont")32))as[w|]eqn:L;[|discriminate V].
rewrite(Ld w eq_refl)in V;injection V as<-;reflexivity.
Qed.
Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. intro E;injection E;auto. Qed.
Lemma one_on:negb(bool_decide((n2w 1:word 64)=n2w 0))=true.
Proof. destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[exfalso;apply bool_decide_spec in Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma select_steps:YA(If stop_guard stop_arm step_arm)+YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))<=28.
Proof. vm_compute;discriminate. Qed.
Lemma set_room {F} (s:state 64 F)k v:room(set_var k v s)=room s/\(has_heap s ->has_heap(set_var k v s)).
Proof. split;[reflexivity|intro H;exact H]. Qed.
Lemma arm_paid {F} C(s:state 64 F):has_heap s ->YdR C s(Assign Local(strlit "done")(panLang.Const(n2w 1))) (YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))).
Proof.
intros H r t k E Nt W;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
destruct(is_valid_value _ _ _)in E;injection E as<- <-.
- destruct(set_room s(strlit "done")(Val(panSem.Word(n2w 1))))as(R&K);split;[cbn[owed resumes];repeat match goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>change(room u)with(room s)end end;lia|intros _;exact(K H)].
- split;[cbn[owed resumes];lia|discriminate].
Qed.
Lemma done_select {F} C(s:state 64 F):Yl3 s ->has_heap s ->YdR C(YaZ s)Yex 28.
Proof.
intros D H r t k E Nt W;destruct step_shape as(Sh&Arm&_);rewrite Sh in E,W;pose proof select_steps as Few.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval(YaZ s)stop_guard)as[v|]eqn:V.
- pose proof(done_guard s v D V)as Ev;subst v;cbn[ValWord]in E,W;rewrite one_on in E,W;cbn iota beta in E,W.
rewrite<-?YaO in W;rewrite Arm in E,W.
destruct(Yaz YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))(YaZ s))as[j J];rewrite J in W.
rewrite Arm in Few;assert(Wk:YA(If stop_guard(Assign Local(strlit "done")(panLang.Const(n2w 1)))step_arm)+j=k)by exact(same_some _ _ W);clear W;subst k.
destruct(arm_paid C(YaZ s)(proj2(set_room s(strlit "done")(ValWord(n2w 0)))H)_ _ _ E Nt J)as(X&Y).
split;[lia|exact Y].
- injection E as<- <-;injection W as<-;split;[cbn[owed resumes];lia|discriminate].
Qed.
Definition done_round:N:=Eval vm_compute in 28+revert_exit_flat.
Definition done_exit:N:=Eval vm_compute in 2+(1+done_round).
Print done_exit.
Definition done_rounds {F} C(start:state 64 F)b:=forall s,reached QG.entry_call start YR s ->Yl3 s ->mapped s ->has_heap s ->YdR C s YR b.
Theorem done_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>done_rounds lean_rate(set_clock k s0)done_exit).
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Given(Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Qdhu.hot_environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At Dw M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:YcM QdYL.witness_rate YR s(Qff.Ybh Qdhu.hot_layers)).
{ intros f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+done_round)eq_refl _).
refine(YPI _ s 28 revert_exit_flat _(proj1 M)M H _ _ _ _).
- vm_compute;discriminate.
- vm_compute;discriminate.
- exact(done_select lean_rate s Dw H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End QeuI.
Module QeuJ.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qjq Qdx Qcg Qff QsL Qoq.
Open Scope N_scope.
Import ListNotations.
Import QGP QeW.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qff Qdja QJL QdXe Qdjj Qdji Qdjb.
Import QsT QdjX Qdjd.
Definition low_total:N:=Eval vm_compute in ledger_total 98 quick_price done_exit revert_exit YFk(YFk+98).
Theorem low_frames:YkR Yfd ->Yyx lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 quick_price done_exit revert_exit YFk(YFk+98)).
refine(system_rated_frames _ _ _ _ _ _(quick_given quick_price Qdji.checked G)(revert_dear YwR G)(finished_dear YwR G));vm_compute;discriminate.
Qed.
End QeuJ.
Module QeuK.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ Qzy.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 QdjX.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qdjc.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=Yel lean_rate(known(YbL extras)sharp_rows)Yea 200 base_names[(strlit "htab_set",([top;top;top],QdVR.YJ9));(strlit "get_code",([top;top],QdjL.code_price));(strlit "ws_get_account_optional",([top],fast_price))].
Definition base_walk:=walk lean_rate(known(YbL extras)sharp_rows)Yea base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QedQ.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QedQ.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QedQ.code_steps+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in QedQ.Yltu+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(YbL extras)sharp_rows)Yea auth_rates 200[].
Import Qcg QdpS QjS.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk QedQ.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QedQ.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QDY.Yrk YP7 QedQ.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaI YP7(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End QeuK.
Module QeuL.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qfk Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH QdRK QaH QyN QdRM QdRa QdRd QdqG QdqH QdqJ QdqK QdqN QdqR Qdkk QdUH QdqO.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem Ymrz:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Ya8 _ _ _(Yab _ _ Ycn Yl4O)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ycn YlcS) (Yab _ _ YlcT(Yab _ _ covered_creation_finish(Yab _ _ Depth(Yab _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Ya8 _ _ _(Yab _ _ Ycn Call)).
intros input ctxt s0 k((M&_) &P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QeuL.
