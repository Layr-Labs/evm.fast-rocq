From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0064 ProofBatch0094 ProofBatch0096 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0103 ProofBatch0107 ProofBatch0127 ProofBatch0130 ProofBatch0145 ProofBatch0171.
From Candidate Require Import ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172Rate10 ProofBatch0172TightEnd ProofBatch0172Frames10 ProofBatch0172RateFix ProofBatch0172FramesFix ProofBatch0173AccessSys ProofBatch0173Tight20 ProofBatch0173Tx28744 ProofBatch0173FlatCuts.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.

(* Combine RateFix/FramesFix, TightEnd20 (20T state root + 710k small WD trie),
   AccessSys (AccessList + heap-billed System/Requests + StableReceipt),
   Tx28744 (28,744 B/tx, 8,171 rows), FlatCuts (ThinMerkleFix + HeaderFix + WithdrawalsHeapFix),
   and StackRate/ClockRate into the unified Wave-3 certificate. *)

Import ListNotations.
Module SysDir.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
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
Import QVY.
Import Qig Qah.
Import QAO.
Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.
Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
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
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.
Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
Import QtB QrX Qvu QpJ QhO QcnE.
Import Qmd.
Import QaDa Qa7H Qcg.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaGn.
Import Qag2 QdTe Qth Qah QaT.
Theorem YjkE input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
reached YbG b YbX z ->YbhM start sys out en packet bs pl rows n bo arr ->
StorageSpace.joint lower sys b z.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_cast_no_check(eq_refl true))ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(KeepTables.Yk1M input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(KeepA & OuterKept & h0 & outer & sources & LowRows & Dir0 & Rt & All).
exact(StorageSpace.pack start sys b z bs tx msg fence first _ _ h0 outer sources lower
 (conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)) (Yn _ _ _ _ _ _ (Yn _ _ _ _ _ _ Root Sys) (Yn _ _ _ _ _ _ Build Site))
 Limit Fields (proj1 Input) KeepA OuterKept Rt (fun _ _ J=>or_intror J) Dir0 LowRows All).
Qed.

End SysDir.
Module SysSites.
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
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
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
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.
Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRl QbEN Qb0H QaGn Qat4.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5l Qcg QbJ Qac QhO QagJ QiJ QD0.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:Yb3 start(lower+1).
Hypothesis Txs:Ygd start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem at_site sys:reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys YeX inc ->
 reached Ybk inc YbG b ->Yl b=Yl inc ->
 reached YbG b account_loop fh ->Yl fh=Yl b ->
 evaluate(account_loop,fh)=(None,z) ->reached YbG b YbX z ->lower+1+1<=clock z ->StorageSpace.joint (lower+1) sys b z.
Proof.
intros Root0 inc b fh z Route Build Frame Visit Entry Loop Tail Time.
pose proof(Yad _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
destruct(SystemOrigin.Ydca input ctxt s0 k lower inc sys D U P Seeds Txs Root0 Route ltac:(lia))
as(out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(SysDir.YjkE input ctxt s0 k sys out inc b fh z packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts).
Qed.
End At.
Theorem packed:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
(forall st,reached sys_body sys Yro st ->room st+22000<=room sys) /\
forall inc b fh z,reached sys_body sys YeX inc ->
 reached Ybk inc YbG b ->Yl b=Yl inc ->
 reached YbG b account_loop fh ->Yl fh=Yl b ->
 evaluate(account_loop,fh)=(None,z) ->reached YbG b YbX z ->StorageSpace.joint 0 sys b z).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
split.
- intros st At;exact(FreshBase.initial_gap (set_clock(k+2)s0)(YhN 2 sys)(YhN 2 st)true M B Sites
   (You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail;apply(StorageSpace.down 2 1 sys b z ltac:(lia)).
  exact(at_site input ctxt s0(k+2)0 D U1 P1 Seeds Txs (YhN 2 sys)(You 2 _ _ _ _ Root)
    (YhN 2 inc)(YhN 2 b)(YhN 2 fh)(YhN 2 z)
    (You 2 _ _ _ _ Route)(You 2 _ _ _ _ Build)Frame
    (You 2 _ _ _ _ Visit)Entry(YaXf 2 _ _ _ _ Loop ltac:(discriminate))
    (You 2 _ _ _ _ Tail)(N.le_add_l _ _)).
Qed.

End SysSites.
Module SystemBuilderFix2.
Import Qb0I QbkB Base Classical words lemmas finite_map string mlstring panLang panSem asm Ast panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra SourceSemantics QVB QSI QS9 QGy QVA Qsx Qfi Qrp QhZ QTR QfX QpK Qp0 QTQ list.
Import QeI QtV Qfb Qu1 QHX Qml QDs Qut QqF QqE QUn QBx Qpc QXV Qkz QxP QkE QLl QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6 QM9 QvI QeS QdK QaS QfC QJ Qaa QhQ QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1 QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn QaRt QaWu Qcg QbJ QaUa HostMemory QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.
Import Qac QJV Qam Qaf QbkD QbdZ Qbhe Qa2v QdYb QOT Qa0F QaOU Qbbw QbkJ QbQ9 Qbov Q5l QbRg QdYc QbVQ Qbyl.
Open Scope N_scope.
Import QcRp Qb7x AccountFix CountFix OuterFix RateTerminal.
Local Opaque Ydw YbX source_work evaluate Yi guestAst.
Import BuilderFix Qb0I QbkB.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->
forall d,(forall z,reached Ysy sys Yro z ->room sys<=room z+d) ->
(forall z,reached Ysy sys YbX z ->room sys<=room z+d) ->
Ych account_rate Ysy sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ SystemSites.paid_sites
 (YaI _ _ SysSites.packed(YaI _ _ economical_rate ScanFix.Ylsw))))).
intros input ctxt s0 k(Facts & Sites & Packed & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
destruct(Sites sys Root)as(Accounts & _).
change(reached Ysy sys Yro s)in At;change(Yga account_rate s Yro(low_builder+low_both*d)).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(BuildRoute.Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs & Inside).
destruct(Accounts inc b Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).

destruct(Packed sys Root)as(Gap & Joint).
pose proof Ts as Tb;pose proof Slot as Sb;pose proof Cell as Cb.
change(room b)with(room(Yl b))in Took;rewrite <-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(Yaj(Yl b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(Yaj(Yl b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.

pose proof(Gap s At)as BaseRoom.
refine(Yacf account_rate s Yro _ _
 (CountFix.builder_counted s(OuterFix.rest(w2n m)d)
  tx acc m Ms Hs Ts Slot Cell _)
 (low_counted(w2n m)d ltac:(lia)ltac:(lia))).

intros z Rz fh Visit Entry Run Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Z.
pose proof(Joint inc b fh z Seen Build Fb
 (Yn _ _ _ _ _ _ Inside Visit)
 (eq_trans Entry Fs)Run
 (Yn _ _ _ _ _ _ Inside Rz)tx acc m Tb Sb Cb)as Pack.
refine(OuterFix.tail_from_low account_rate sys z(w2n m)d
 Mz Hz Pack ltac:(lia)(Bound z Z)_ _).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YPG Qco2.witness_rate account_rate x _ _ _ _ Mx Hx _);[apply N.leb_le;vm_cast_no_check(eq_refl true)|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(Yn _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
End SystemBuilderFix2.

Module SystemPriceFix.
Import Base Classical words finite_map alist string mlstring panLang panSem panProps asm Ast HostMemory.
Import Lia ZArith option extra list rich_list ffi SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation GasLimit Submission.
Import QU QT Qaf Qab Qae Qam Qad Qac Qai Qa8 QbJ QeW QpZ QCA Qbu QaL Qbo QlL.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import QaSb QcL Qaw QdC Qax QdVu QcQn QbkB Qbmp Qa4S Qws Q5l QbEN Qa2v QaRr Qbmu Qbvo QOT QNZ.
Import Qded Qdef QbQ9 QdVB SeedFix SignerFix SystemBuilderFix.
Import Qcg QpJ QhO QiJ QbQS Qb6W BuilderFix SystemMerge Qgl Qgi QhM QkJ QG QN QQ QJ Qay QaH Qdx Qdt Q3a.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 YoU) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 YoU) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(merge_flat+0)+exit_fee).
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_bytes.
Definition C_min:=FramesFix.R_exec+both_bytes.
Lemma fits_loop:C_min<=LoopFix.C_new.
Proof.
  apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Local Abbreviation plain := (row_price[] (Yh7 YoU)low_rows).
Local Abbreviation system_quote :=
  (QbQS.surcharge small_entry plain (Yh7 YoU)(Ydb low_rows)Ysy).
Definition system_flat:N:=Eval vm_compute in match system_quote with Some n=>n|None=>0 end.
Lemma quote_ok:system_quote=Some system_flat.
Proof. vm_cast_no_check(eq_refl(Some system_flat)). Qed.
Local Opaque Yh7 YoU low_rows row_price QbQS.surcharge Ydb.
Lemma paid_at(start x:state 64 HostMemory.HostMemory)
 (G:List.Forall(Ycg QG.entry_call start)YoU)
 (Rx:reached QG.entry_call start Ysy x)
 (Paid:Yfq FramesFix.R_exec Ysy x(Ydb low_rows)) d
 (Builder:Ych FramesFix.R_exec Ysy x YaiT(low_builder+low_both*d))
 (Cheap:Ycj Ysy x merge_program(merge_flat+merge_bytes*d)):
 Ych FramesFix.R_exec Ysy x Ysy(system_flat+both_bytes*d).
Proof.
assert(Gl:List.Forall(Ycg Ysy x)YoU).
{ refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Ysy x YoU Gl)as E.
assert(Plain:forall p n,plain p=Some n ->Ych FramesFix.R_exec Ysy x p n).
{ intros p n;exact(Yatu FramesFix.R_exec Ysy x[] (Yh7 YoU)low_rows p n E(List.Forall_nil _)Paid). }
assert(Body:Ych FramesFix.R_exec Ysy x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite Qcg.incorporation_body_exact.
assert(Ret:Ych FramesFix.R_exec Ysy x short_exit exit_fee).
{ exact(Yatu FramesFix.R_exec Ysy x[] (Yh7 YoU) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych FramesFix.R_exec Ysy x YbuC(small_exit+merge_bytes*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_flat+merge_bytes*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS FramesFix.R_exec Ysy x merge_program(merge_flat+merge_bytes*d)ltac:(vm_cast_no_check(eq_refl true))Cheap).
+ vm_cast_no_check(eq_refl true).
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_cast_no_check(eq_refl true).
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(QbQS.surcharge_ok small_entry plain(Yh7 YoU)(Ydb low_rows)FramesFix.R_exec Ysy x(both_bytes*d)
 Plain E Paid Body Ysy system_flat quote_ok).
Qed.
Import QbEO Qb0z Qced.
Theorem system_paid C:C_min<=C ->YGj C Ysy system_flat.
Proof.
intro Le;refine(Yb9 _ _ _(YaI _ _(SeedFix.low_lists(YaUP YaTe YaXD)QbEO.sharp_blob_price)
 (YaI _ _ SystemBuilderFix2.low_heap_delta SystemMerge.Yfe0))).
intros input ctxt s0 k((L & Rows) & Build & Merge)x Rx M H.
assert(Fl:floor_ok Ysy=true)by(vm_cast_no_check(eq_refl true)).
refine(YPG C_min C x Ysy system_flat Le Fl M H _).
refine(SystemDebit.settle FramesFix.R_exec system_flat both_bytes x M H Fl _).
intros d A B D.
assert(Cheap:Ycj Ysy x merge_program(merge_flat+merge_bytes*d)).
{ intros s r t j At _;exact(Merge x s Rx At d D r t j). }
exact(paid_at _ _ L Rx(Rows x Rx)d(Build x Rx d A B)Cheap x(reached_root _ _)M H).
Qed.
Definition checked:=Eval vm_compute in match QcBc.YdmI system_flat with Some k=>k|None=>0 end.
Definition tail:=Eval vm_compute in match Qa4S.YayX checked with Some k=>k|None=>0 end.
Definition request_fee:=200+StableReceipt.receipt_extra+tail.
Lemma check_ok:QcBc.YdmI system_flat=Some checked.
Proof. vm_cast_no_check(eq_refl(Some checked)). Qed.
Lemma tail_ok:Qa4S.YayX checked=Some tail.
Proof. vm_cast_no_check(eq_refl(Some tail)). Qed.
Theorem request_paid C:C_min<=C ->YGj C QdgP.request_program request_fee.
Proof.
intro Le;refine(Yb9 _ _ _(YaI _ _(YaI _ _ QaKr.covered_table QcBc.Ykzs) (YaI _ _ (system_paid C Le) StableScan.YicP))).
intros input ctxt s0 k((Env & Recent) & Sys & Scan).
exact(StableFees.requests_paid C _ _ Env checked tail Scan
 (QcBc.checked_paid C _ _ Recent system_flat checked Sys check_ok)tail_ok).
Qed.
End SystemPriceFix.

Module PoolWave2.
Import Q6j QI5 QUG Qn2 QqZ Qr6 QsT QuY Qnw QQa Q9u QT6 QSx Qig.
Import Qaq0 QapP QTP Qaq1 QarA Qaqb QVe QamB QalA QMR Lia QagS QG8 Q1A.
Import Qafb QtG Qaiu QaoH QNC QRA QXx Qvq QfG Q1y Qzn QDN Qat2 QSa.
Import Qago Qaiv QabD Qari Q6J QabR Qahy QKB QCn Qtb Qt8 QxB QxS Qako.
Import QLL QKP QRw QaKV QaIx QaKW Qasp Qafo Qab9 QaMv QaL8 QaOl Qad9 Qajl.
Import Qawf QaL7 Qahz QaBL QaOm QaL9 QaOo QavF QaM9 Qaz9 Q7Y QjQ QGn panLang.
Import ffi string mlstring Base extra GasLimit Submission Relations panSem lemmas asm finite_map alist panProps.
Import words alignment option ZArith Classical SourceAllocation Ast Challenge NatE Observations SourceSemantics SubmissionModel pan_commonProps HostMemory.
Import Classical_Prop list rich_list FunctionalExtensionality PropExtensionality List QCA Qbo QaL Qc4 QG QN QJ Qaf.
Import Qcq QaO Qar Qas Qac QU Qae Qtm Qa2 ProtectedGlobal Qau Q3U QT QQL.
Import Q3L QaM Qat QA9 Q3K Quu Ql7 QcR Qbu QVq QMX Qbe Qa3 Qei.
Import QbD Qc2 QgF Qa8 Qah Qb2 Qiu QbK Qdv Qd5 QaLb QdR Qa4 QfT.
Import Qd8 Qct QeZ QcG Qde Qa0 Qfa Qbz QbO Qef QcN Qgy QeB Qcw.
Import Q49 QbN Q0w QaPq QnV Qbw QaH Qay Qa5 QaRZ Qax QaZ Qxb Qbk.
Import QZZ QEY Qgi Qgl QhM QkJ Qazw QayF QdC QcB QaBs QbkA QaU QvI.
Import QzC QaP Qh4 QnC QaT8 QmQ Qa83 Qam Qb0 Qb6 QbES QbL2 QRM QbQS.
Import QbBx QiJ Qb6X Qbvl QKE Qcfc Qcfd QbVP Qcfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzL QdgP Qbvz Qb6F Qa7O QbFe Qb2 QbkB QiJ QmQ Qgl QhM QkJ Qxn.
Import QcSg Qh4 Classical_Prop QBx Qb1c QbVS Qdg8 Qgi QnC PoolFix.
Import WithdrawalsHeapFix WithdrawalsHeapFix.PoolWave3.
Local Opaque WithdrawalsHeapFix.PoolWave3.pool TightEnd20.end_allowance_small TightEnd20.end_allowance_wide.
Theorem pooled(p:prices)rate a b short_b d k large spent:
WithdrawalsHeapFix.byte_rate<=rate -> TightEnd20.end_rate_floor<=rate -> YGj rate Ysy a -> YGj rate YeU b ->
covered_starts(fun _ _ s0 k=> ~QbVS.Ycbd(set_clock k s0) ->Ych rate QG.entry_call(set_clock k s0)YeU short_b) -> YGj rate request_program d ->
WithdrawalsHeapFix.PoolWave3.pool(WithdrawalsHeapFix.wd_heap_cost true)(TightEnd20.end_allowance_wide(Y0L p)) (Y0L p)a short_b d 15%nat YaW=Some large ->
WithdrawalsHeapFix.PoolWave3.pool(WithdrawalsHeapFix.wd_heap_cost false)(TightEnd20.end_allowance_small(Y0L p)) (Y0L p)a b d 15%nat YaW=Some k ->
PoolFix.R<=rate -> k+(rate-PoolFix.R)*234880305<=spent ->
large+(rate-PoolFix.R)*203641025<=spent ->
1000<=spent ->
PoolFix.carry p spent.
Proof.
intros Cheap Big S T T2 Req Full Price Shared SmallCap Lower Gap.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _(WithdrawalsHeapFix.wd_heap_phase rate false Cheap)(WithdrawalsHeapFix.wd_paid rate Cheap))))
(YaI _ _(QdX8.covered_bloom_call_late 17 ltac:(lia)(Qb6F.YcMI Ydh Yf7))
(YaI _ _(YaI _ _(TightEnd20.covered_finish_small rate Big)(TightEnd20.covered_finish_wide rate Big))(YaI _ _ S(YaI _ _ T(YaI _ _ T2 Req))))))).
intros input ctxt s0 r((D & Facts & Wd & FullWd) & CheapBloom & (FinishSmall & FinishWide) & System & Rows & Few & Request)Calls.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
assert(Bloom:Ycj QG.entry_call(set_clock r s0)YyD bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);apply N.leb_le;vm_cast_no_check(eq_refl true). }
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock r s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u At Mu H z v j E Nt W.
rename Rows into Loop.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)Ysy sys))as[(sys & Reach)|Absent].
2:{ rewrite YiNn in At,E,W.
pose proof(QdYa.Ylla _ _ _ _ _ _ _ _ QaDZ.YcEB Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ (N.le_trans _ _ _ Gap (N.le_add_r _ _))));apply N.leb_le;vm_cast_no_check(eq_refl true). }
destruct(QbVS.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp & Ph & Low & High)&Size).
assert(Reduced:room u<=234880305).
{ rewrite(YD9 u hp Ph High);change(w2n Yy)with 2952790016;lia. }
destruct(classic(QbVS.Ycbd(set_clock r s0)))as[Small|NotSmall].
2:{ destruct Size as[Bad|(hh & Hh & Lh & Th)];[contradiction|].
assert(Red:room u<=203641025).
{ rewrite(YD9 u hh Hh Th);change(w2n Yy)with 2952790016;lia. }
pose proof(WithdrawalsHeapFix.PoolWave3.pool_ok(WithdrawalsHeapFix.wd_heap_cost true)(TightEnd20.end_allowance_wide(Y0L p)) (set_clock r s0) (Y0L p)rate a short_b d M Bloom Calls System Request FullWd (Few NotSmall)(FinishWide (Y0L p) Calls) large Full u At Mu H z v j E Nt W)as X.
exact(PoolFix.settle _ _ _ _ _ _ Shared Lower Red X). }
pose proof(WithdrawalsHeapFix.PoolWave3.pool_ok(WithdrawalsHeapFix.wd_heap_cost false)(TightEnd20.end_allowance_small(Y0L p)) (set_clock r s0) (Y0L p)rate a b d M Bloom Calls System Request (Wd(fun _=>Small)) Loop (FinishSmall Small (Y0L p) Calls) k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(PoolFix.settle _ _ _ _ _ _ Shared SmallCap Reduced X).
Qed.
End PoolWave2.

Module BudgetWave2.
Import Base Challenge NatE SubmissionModel Submission QnM QmQ QbLW QJ.
Open Scope N_scope.
Import QBz QbkB Qded QbBP Qbvz QdgP Qb1c Qh4 Qb2 QzL QdYO PoolFix PoolWave2.
Definition phases:=replaced AccessSys.phases Header HeaderFix.payload_price.
Definition C_new:=LoopFix.C_new.
Definition system_flat:=SystemPriceFix.system_flat.
Definition request_fee:=SystemPriceFix.request_fee.
Definition live_loop:=Tx28744.live_loop.
Definition Ye9d:=Tx28744.short_loop.
Local Opaque WithdrawalsHeapFix.PoolWave3.pool.
Definition finish_small:=TightEnd20.end_allowance_small(Y0L phases).
Definition finish_wide:=TightEnd20.end_allowance_wide(Y0L phases).
Local Abbreviation quote_small b:=(WithdrawalsHeapFix.PoolWave3.pool(WithdrawalsHeapFix.wd_heap_cost false) finish_small (Y0L phases) system_flat b request_fee 15%nat YaW).
Local Abbreviation quote_wide b:=(WithdrawalsHeapFix.PoolWave3.pool(WithdrawalsHeapFix.wd_heap_cost true) finish_wide (Y0L phases) system_flat b request_fee 15%nat YaW).
Definition allowance:=Eval vm_compute in HeapPairing.value(quote_small live_loop).
Definition YcDT:=Eval vm_compute in HeapPairing.value(quote_wide Ye9d).
Lemma full_ok:quote_wide Ye9d=Some YcDT.
Proof. vm_cast_no_check(eq_refl(Some YcDT)). Qed.
Lemma small_ok:quote_small live_loop=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition remainder_price:=Eval vm_compute in
N.max(allowance+(C_new-R)*234880305)(YcDT+(C_new-R)*203641025).
Lemma budget:PoolFix.carry phases remainder_price.
Proof.
refine(PoolWave2.pooled phases C_new system_flat live_loop Ye9d request_fee allowance YcDT remainder_price _ _
 (SystemPriceFix.system_paid C_new SystemPriceFix.fits_loop)
 Tx28744.live_loop_paid Tx28744.short_loop_paid
 (SystemPriceFix.request_paid C_new SystemPriceFix.fits_loop)
 full_ok small_ok _ _ _ _).
all:apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
End BudgetWave2.

Module AttemptWave2.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm panLang panSem panProps.
Import SourceSemantics Ast Qa5 QhQ QU QaH Qay Qdt QT QN Qb3 Qiz Qi2 QtJ.
Import Qa0 Qyy QNP QNp Qjl QUx Qaq2 Qdn Qml Qaxk Qu1 QMd QUn QBx.
Import QJ QbN QaP Qbe QbbJ Qat Qb6 QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qgi Qgl QmQ Qqf Qb7F Qb0 QzL Qoy QdC QcB Qau QhM Qb2 QiJ.
Import Qh4 HeapPath PoolFix AttemptFix BudgetWave2 QdYO QcSo ListNotations.
Local Opaque spine.
Local Abbreviation block_quote:=(spine Qbvz.block_known 17%nat Yjd remainder_price).
Definition block_flat:=Eval vm_compute in read_price block_quote.
Definition run_flat:=1+((YI exec+block_flat)+post_flat).
Local Abbreviation suffix_quote:=(spine fast_static 20%nat after_hash run_flat).
Definition suffix_flat:=Eval vm_compute in read_price suffix_quote.
Definition site_flat:=YI site+(RateHashes.hashes_flat+suffix_flat)+R*251658241.
Local Abbreviation env_w3:=(HeaderFix.head_env(BudgetWave2.phases Init)).
Local Abbreviation attempt_quote:=(region_quote(hash_cut site_flat)(YaWW YI)env_w3 attempt).
Definition full:=Eval vm_compute in read_price attempt_quote.
Lemma checked_block:block_quote=Some block_flat.
Proof. vm_cast_no_check(eq_refl(Some block_flat)). Qed.
Lemma checked_suffix:suffix_quote=Some suffix_flat.
Proof. vm_cast_no_check(eq_refl(Some suffix_flat)). Qed.
Lemma checked_attempt:attempt_quote=Some full.
Proof. vm_cast_no_check(eq_refl(Some full)). Qed.
Lemma site_only_w2:marked_regions(hash_cut site_flat)attempt=[(site,site_flat)].
Proof. vm_cast_no_check(eq_refl [(site,site_flat)]). Qed.
Local Opaque spine tail_at Yjd YaW after_hash attempt Qbvz.block_known fast_static.
Section Run.
Variable start:state 64 HostMemory.HostMemory.
Hypothesis Db:Ycj root start(Yh guestFn_nodedb_build)returning_price.
Hypothesis Si:Ycj root start(Yh guestFn_state_init)(BudgetWave2.phases Init).
Hypothesis Ph:Ycj root start(Yh guestFn_payload_header)HeaderFix.payload_price.
Hypothesis Ready:forall u,reached root start YRp u ->has_heap u /\ room u<=251658241.
Hypothesis Block:Qco6.finish_paid R root start YaW remainder_price.
Lemma block_end:Qco6.finish_paid R root start Yjd block_flat.
Proof.
refine(spine_ok R start Qbvz.block_known _ 17%nat _ _ _ checked_block _).
- intros f ps p sh n D H;apply Yfu;exact(Qbvz.block_known_sound _ _ _ _ _ _ D H).
- rewrite block_stop;exact Block.
Qed.
Lemma after_end:Qco6.finish_paid R root start after_hash suffix_flat.
Proof.
pose proof(fast_static_sound _ _ _ Db)as Env.
refine(spine_ok R start fast_static Env 20%nat _ _ _ checked_suffix _).
rewrite attempt_stop;unfold run_flat.
eapply end_seq;[unfold exec;apply end_call|exact(YSo _ _ _ _ Env _ _ (YVN _) checked_post)].
intros ps p rt D;rewrite(proj1(proj2(proj2 attempt_decls)))in D;injection D as _ <- _;exact block_end.
Qed.
Lemma paid_site:Ycj root start site site_flat.
Proof.
intros s r t k At M E Nt W.
refine(bind_end R start(fun _=>True)(fun _=>R*251658241)
 (strlit "vvh") One(strlit "is_valid_versioned_hashes")[Var Local(strlit "si")]
 after_hash RateHashes.hashes_flat suffix_flat _ _ after_end s At M I r t k E Nt W).
- intros ps p rt D;rewrite(proj2(proj2(proj2 attempt_decls)))in D;injection D as _ <- _;apply RateHashes.hashes_ok.
- intros x u p _ _ Site(ps & rt & D).
rewrite(proj2(proj2(proj2 attempt_decls)))in D;injection D as _ <- _.
destruct(Ready u Site)as[H L];split;[exact H|apply N.mul_le_mono_l;exact L].
Qed.
Theorem paid_attempt:Ycj root start attempt full.
Proof.
refine(Yabo(hash_cut site_flat)(YaWW YI)env_w3(reached root start)(fun _=>true)_ (HeaderFix.prefix_env start (BudgetWave2.phases Init) Db Si Ph) attempt full _ _ checked_attempt).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- apply Y3M;rewrite site_only_w2;intros q m[E|[]];injection E as <- <-;exact paid_site.
- apply Qbvz.loops_checks,loops.
Qed.
End Run.
End AttemptWave2.

Module ResultWave2.
Import Base Classical string finite_map mlstring panLang panSem panProps ffi Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory Submission QG Qkq Qi1 QMT QaH Qay QN QT QQ QJ.
Import Qaj QbVX QBz QhZ QBx Qb0 QjV Qgi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QmQ Classical_Prop QcRY QdYx QdYO.
Definition phases := BudgetWave2.phases.
Definition cost (p:prices) :=
  1+(p Main+ThinMerkleFix.thin_merkle+(AttemptWave2.full+119)).
Definition work :=
  N.max (phases Oversized) (cost phases).
Local Opaque AttemptWave2.full ThinMerkleFix.thin_merkle.
Lemma off_le (p:prices) :
  1+(p Main+ThinMerkleFix.thin_merkle+119) <= cost p.
Proof.
  unfold cost.
  apply N.add_le_mono_l.
  apply N.add_le_mono_l.
  apply N.le_add_l.
Qed.
Theorem joint_cover : Ydo2 work.
Proof.
  pose proof
    (HeaderFix.install AccessSys.phases AccessSys.phases_ok)
    as H.
  set (p:=phases) in *.
  intros input Gas out events E O.
  destruct (N.ltb_spec 1073741808 (Yyj input))
    as [Big|Fits].
  { apply (YcF0 input out (p Oversized)).
    - apply N.le_max_l.
    - exact (H Oversized input out Big). }
  apply (YcF0 input out (cost p)); [apply N.le_max_r|].
  intros ctxt s0 k res t j C D Run Outcome Work.
  assert (Map:mapped (set_clock k s0))
    by (split;
        [exact (evaluate_decls_functions _ guestAst s0 D)
        |exact (YQ guestAst _ s0 D)]).
  pose proof
    (ThinMerkleFix.thin_merkle_phase input ctxt s0 k D)
    as Hash.
  assert (MainCost:forall n,
    Ycj QG.entry_call (set_clock k s0)
      (Yh guestFn_run_attempt) n ->
    j <= 1+(p Main+ThinMerkleFix.thin_merkle+(n+119))).
  { intros n Try.
    pose proof
      (H Main input Gas out events E O
        ctxt s0 k res t C D Run Outcome _ _
        Hash (Yd6b _ _ _ Try))
      as Whole.
    exact (YdtM (set_clock k s0) _ Map Whole res t j
      Run ltac:(intros ->; exact Outcome) Work). }
  destruct (classic
    (exists u,
      reached QG.entry_call (set_clock k s0)
        (Yh guestFn_run_attempt) u))
    as [(en & Seen)|Off].
  2:{
    refine (N.le_trans _ _ _ (MainCost 0 _) (off_le p)).
    intros a x z l Reach.
    exfalso.
    apply Off.
    exists a.
    exact Reach.
  }
  unfold cost.
  apply (MainCost AttemptWave2.full).
  pose proof (QMT.YeBv input ctxt s0 k en D Seen)
    as Allowed.
  assert (Use:forall Q, covered_starts Q -> Q input ctxt s0 k).
  { unfold YbxH in Allowed.
    apply andb_true_iff in Allowed as (Hdr & S).
    apply andb_true_iff in Hdr as (A & P).
    apply N.eqb_eq in A,P.
    apply N.leb_le in S.
    assert (Budget:le64 input 474 <= 200000000)
      by (change
            (le64 input (YPD input+412) <= 200000000) in Gas;
          rewrite P in Gas;
          exact Gas).
    intros Q HQ.
    exact (HQ input Gas out events E O A P Budget S
      ctxt s0 k res t C D Run Outcome). }
  refine (AttemptWave2.paid_attempt (set_clock k s0)
    (QdYK.Yiy4 input ctxt s0 k D Gas)
    (Use _ (H Init))
    (Use _ (H Header))
    (Use _ AttemptFix.sites_ready) _).
  apply (Use _ BudgetWave2.budget).
  exact (Yedt (set_clock k s0) p
    (Use _ (H PayloadTrie))
    (Use _ (H SystemCall))
    (Use _ (H Withdrawals))
    (Use _ (H Requests))
    (Use _ (H AccessList))
    (Use _ (H AccessCheck))
    (Use _ (H StateRoot))).
Qed.
End ResultWave2.

Module Wave2Cert.
Import Base Challenge NatE SubmissionModel Submission QjV QnM QdYO QcBh QcoX QbRf Qdht Qce2 QdWR QbkN.
Open Scope N_scope.
Definition work:N:=Eval vm_compute in ResultWave2.work.
Lemma work_checked:ResultWave2.work=work.
Proof. vm_cast_no_check(eq_refl work). Qed.
Definition bound:N:=Eval vm_compute in QbRf.Yfj6(Qdht.tight(QcBh.budget_ticks work)(QcoX.budget_ticks work)).
Lemma bound_checked:QbRf.Yfj6(Qdht.tight(QcBh.budget_ticks work)(QcoX.budget_ticks work))=bound.
Proof. vm_cast_no_check(eq_refl bound). Qed.
Theorem certificate:
Certificate(YT6 baselineSubmission bound)(finite bound).
Proof.
  assert (Cov : Ydo2 work) by (rewrite <-work_checked; exact ResultWave2.joint_cover).
  rewrite <-bound_checked.
  apply QbRf.YjHP, Qce2.clock_word_inputs, Qdht.charged_inputs.
  - apply QdYO.YlxW.
  - intros input gas out events src ok.
    exact (QcBh.work_clock input out work (Cov input gas out events src ok)).
  - intros input gas out events src ok.
    pose proof (QcoX.YlaK input out events work src (Cov input gas out events src ok)) as Run.
    destruct (QdWR.Yjwj input QbkN.Y1f out events _ QbkN.Yb1G Run) as (r&u&E&O&_).
    exists r, u; split; [exact E | split; intros ->; exact O].
Qed.
Definition audit:=Eval vm_compute in
 (LoopFix.R_exec,LoopFix.C_new,FramesFix.unit_fee,SignerFix.signer_flat,
  Tx28744.both_iteration_flat,Tx28744.row_fee,Tx28744.live_loop,Tx28744.short_loop,
  SystemPriceFix.C_min,SystemPriceFix.system_flat,SystemPriceFix.request_fee,
  AccessSys.access_list,WithdrawalsHeapFix.wd_heap_cost false,WithdrawalsHeapFix.wd_heap_cost true,
  ThinMerkleFix.thin_merkle,HeaderFix.payload_price,
  TightEnd20.fixed_intercept_small,TightEnd20.fixed_intercept_wide,
  BudgetWave2.allowance,BudgetWave2.YcDT,BudgetWave2.remainder_price,
  work,bound).
End Wave2Cert.
