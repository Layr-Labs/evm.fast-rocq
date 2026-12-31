From Candidate Require Import ProofBatch0064 ProofBatch0072 ProofBatch0038 ProofBatch0034 ProofBatch0023 ProofBatch0041 ProofBatch0052 ProofBatch0032 ProofBatch0029 ProofBatch0021 ProofBatch0000 ProofBatch0022 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0059 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0005 ProofBatch0063 ProofBatch0039 ProofBatch0068 ProofBatch0040 ProofBatch0046 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0001 ProofBatch0026 ProofBatch0049 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0073 ProofBatch0071 ProofBatch0019 ProofBatch0067 ProofBatch0074 ProofBatch0062 ProofBatch0060 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QRT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf Qco.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad.
Import QbD Qaq.
Import Qaj Qbf Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qnw Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ Qaq Qiq QaE Qad Qbb QbJ Qbf Qaj QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb Qbf QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp QAx QSU Qdu Qbf QbD Qaj Qco Qbs.
  Definition finish_names:=QOW.finish_names.
Definition finish_allow:=QOW.finish_allow.
Definition base_leaf:=QOW.base_leaf.
Definition ev_store:=QOW.ev_store.
Definition handler_leaf:=QOW.handler_leaf.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 Yi guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma YebH(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(Yeb8 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcQ root start P site f args.
  Hypothesis placed:forall de dv(s:state 64 F)dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v).
  End FinishChild.
End QRT.
Module QIo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbf Qul PlacedSites.
Import Qa6 RunInvCont.
Import QfH SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq Qbb QbJ Qbf QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb Qbf QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab Qau QPQ QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp Qm4 QAx QSU Q7W QUM QRT QfH.
Local Opaque Yi guestAst evaluate.
Example restore_quiet:YeV(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
  Import QcK Qdu Qbf.
Definition no_calls(_:funname):=false.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 Yoy.
  Import Qbs.
    Import ProtectedGlobal.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
          End QIo.
Module Qb0k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 Qad SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiQ.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition YebI {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\ aligned 3 stop/\w2n hp<=w2n stop/\w2n stop<=w2n Yy.
  Import QvH.
    End Qb0k.
Module Qb0l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QfH SiteTracker Qbf QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QRT QAx QfH QcK Qdu Qbf QQ QaE Qbs ProtectedGlobal QvH.
Local Opaque Yi guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Example create_facts:YeV(strlit "alloc")=true/\YeV(strlit "memcpy")=true/\ FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
    End Create.
Local Opaque arithmetic_reader arithmetic_read_only Ye9 Yoy.
          End Qb0l.
Module Qb0m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq QaE Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat QaE.
Open Scope N_scope.
Import Qbb QCA Qww QEI Qm6 Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab.
Import QQT QQw QRS.
Import QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU QSz QSc QaP QS9 QSC QSr QSp QaT QTc QDz QOV Quw QTn QTo QjZ QCy QRp.
Import QWj QJU QR6 Qiq FirstDirectRows Qb0j Qb0l QAx Qazu QPQ Qau QcK Qdu QaE QvH.
Local Opaque Yi guestAst evaluate.
    Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qat.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End Commit.
End Qb0m.
Module Qb0n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl QjZ QCy SiteTracker.
Import Qab Qau QPQ Qiq Qag QQT QQw.
Import QJU QDz Quw QOV QaP QPg QSc QQD QRN QR8 QSn QPH QRp QSp QSr QRB QSy QSC QL1 QR5 QQU QWj QR6 QSz Qww QRS.
Local Opaque Yi guestAst evaluate.
  Import Qazu Qazt QSq Qau.
  Import QSb QAx Qb0m Qb0j.
Example jdel_bs_keeps:forallb(Qag.entry_ok(strlit "bs")YeXJ)(functions guestAst) &&Qag.keeps_key(strlit "bs")YeXJ(Yh guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
  End Qb0n.
Module Qb0o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG Qaz QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qa0 QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import Qgp Qym QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN QQ SiteTracker QJ QU QaL Qiq QaE Qad Qbb QbJ QHu QjZ Qkz QeN QCA Qom.
Import alignment.
Import Qey QaP QvH QoA Qaz Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha Qa0 QaT Qat QaE.
Open Scope N_scope.
Import Qaz Qbb QCA.
Import QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl Qm4 QjZ QCy SiteTracker Qac.
Import Qab Qey Qcv QPQ QaL Qiq QQ QaD QQT QQw QKv.
Import Qa0 QDz Quw QOV QaP QPg.
Import QSc QQD QRN QR8 QSn QPH QRp QSp QSr QRB QSy QSC QL1 QR5 QQU QWj QR6 QSz QLx Qww QRS QHu Qazu Qazt QSq Qau QcI QSb QAx Qb0m Qb0j Qb0n QJU QS9.
Local Opaque Yi guestAst evaluate.
  Lemma YebJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->exists f16 f24 f32 f48 f64,List.In f16 fresh/\List.In f24 fresh/\List.In f32 fresh/\List.In f48 fresh/\List.In f64 fresh/\ Yj s tx 16=Word(Yq f16) /\Yj s tx 24=Word(Yq f24) /\Yj s tx 32=Word(Yq f32) /\ Yj s tx 48=Word(Yq f48) /\Yj s tx 64=Word(Yq f64) /\ List.NoDup[Yq f16;Yq f24;Yq f32;Yq f48;Yq f64].
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOm _ _ ND)as(ND1&_);destruct(YOm _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
  Lemma YebK {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:YgV w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[16;24;32;48;64] ->Yj w tx off=Word(Yq r0) ->Ybj w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(YebJ w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&_).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]]; [rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];injection S as E;rewrite(Ya8 w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
  Theorem YebL {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n nj<YbN -> (exists top z fin,evaluate(YMH,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaR s hp outer ->YlH s log(w2n nj)hp outer ->YlH z log(w2n nj+1)top outer) /\ Yyc s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,w2n nj<YbN ->Yyc s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuG en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz)QEq DelStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yde s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeUp s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YMH in Ev.
destruct(YaE(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeXM z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbM _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz;rewrite Tz,Kz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeXN in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in*.
assert(FrEn:Yl en=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YuG en tx log).
{ refine(YeXI s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yl en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeXO en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yyc s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yl en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yl set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(YeWV _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem YebM {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s -> (forall(en u:state 64 F)v,w2n nj<YbN ->Yyc s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuG en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Yde s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeXV root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as[Same|(top&z&fin&Site&Ev&Frame&Ncap&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(YebL Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import QSb QAx Qb0m Qb0j Qazu Qazt QcI.
Lemma w2n_add_small(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
  End Qb0o.
Module Qb0p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import QaP QvH QoA Qbb QHr.
Import QEI QJ8 QI6 QDr Qm6 Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab.
Import QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QDz QOV Quw QTn QTo QjZ QCy QRp Qazu Qazt QPQ Qar QcI QvH Qazv Qb0o QTc QWj QSq QAx Qau Qajg Qfj.
Local Opaque Yi guestAst evaluate.
  Definition YebN {F}(s:state 64 F)(tx:word 64):=forall hp,Yn s hp ->exists r,Yj s tx 24=Word(Yq r) /\YaR s hp r.
  Theorem marks_keep {F}(s t:state 64 F)tx hp stop:YebN s tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<dimword 64 -> (forall a,YA tx 72 a ->memory t a=memory s a) -> (forall r b len a,Yj s tx 24=Word(Yq r) ->YaR s hp r ->YV r b len ->YA b len a ->memory t a=memory s a) ->YebN t tx.
Proof.
intros Mr H Pt Le D B Fit Ktx Kr hq Hq.
pose proof(Yde t stop hq Pt Hq)as Eq;subst hq.
destruct(Mr hp H)as(r&S&Tr);exists r;split.
- unfold Yj in*;rewrite Ktx;[exact S|].
unfold YA;rewrite(w2n_add_small tx 24 ltac:(lia));lia.
- apply(YYT t hp stop r);[|exact Le].
apply(YeM s t hp r Tr D B);intros b len cell Sg C;exact(Kr r b len cell S Tr Sg C).
Qed.
      End Qb0p.
Module Qla.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj6 Qke QLf.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKX QKw QKO Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qbk QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QK3 QLN QMB QNe QLW QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QN5 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QN7 QhS Qms Qhi Qj0 Qh8 QvG.
Import Qom LinRel LinDom.
Import QOB QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC.
Import QvG QIm QOf QCz QMU QON QHq QOU Qy1 QOF.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHr Qnr.
Import QN SiteTracker QJ QaL Qiq Qbb QbJ QjZ Qkz QeN QCA Qom.
Import alignment.
Import Qey QaP QvH QoA Qbb QHr Qbk.
Import QEI QJ8 QI6 QDr Qm6 QaC Qao Qn5 QLG QCy QN FirstDirectRows Qha QaT Qat.
Open Scope N_scope.
Import Qbb QCA.
Import Qww QEI Qm6 FirstDirectRows Qy1 Qnr Qat Qha.
Import QRl SiteTracker.
Import Qab QaC Qcv.
Import QQT QQw QRS QJU QPg.
Import QQD QRN QR8 QSn QPH QRB QSy QL1 QR5 QQU Qiq QR6 QSz QSc QaP QS9 QSC QSr QSp QaT QDz QOV Quw QTn QTo QjZ QCy QRp Qazu Qazt QPQ Qar Qey QcI QvH QaL Qazv Qb0o QTc QWj QSq QAx Qau Qajg Qfj Qb0p.
Local Opaque Yi guestAst evaluate.
  Definition Ykv {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,Yn s hp ->exists r,Yj s base off=Word(Yq r) /\YaR s hp r.
Definition YebO {F}(s:state 64 F)(bs tx msg:word 64):=Ykv s bs 72/\Ykv s tx 24/\Ykv s msg 152/\Ykv s msg 160.
Lemma YebP {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yj s bs 72=Word(Yq r0) ->Ybj s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_&_&Gr&_).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(Yj s bs 72=Word(Yq y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(Ya8 s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma YebQ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->Yj s msg off=Word(Yq r0) ->Ybj s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Wl&Gr&_).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yq y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(Ya8 s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yq y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(Ya8 s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
  Definition YebR(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma YebS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(YebR bs tx msg) ->Yj s base off=Word(Yq r0) ->Ybj s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[YebR List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <- <-.
- exact(YebP s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(YebK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YebQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(YebQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.
  Theorem YebT {F}(s t:state 64 F)base off len hp stop:Ykv s base off ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 -> (forall a,YA base len a ->memory t a=memory s a) -> (forall r b l a,Yj s base off=Word(Yq r) ->YaR s hp r ->YV r b l ->YA b l a ->memory t a=memory s a) ->Ykv t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(Yde t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r&S&Tr);exists r;split.
- unfold Yj in*;rewrite Kb;[exact S|].
unfold YA;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(YYT t hp stop r);[|exact Le].
apply(YeM s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
    End Qla.
Module Q5G.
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
Import QavT Qcb QaC Qck Qat Qqk QKi QmW QDf QAf QbT Qbt QaI QfF QcW Qfn Qb7 Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbJ QaW Qvc QaK QtL Q6S QazV Qazl.
Open Scope N_scope.
Import Qae Qazm QEw Qdg QaK Qaa Qbs.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YebU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper tx log buf address fence first ak hpP,reached body sys Ybe wrapper/\reached Ybe wrapper Ycl process/\ evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid/\ Ya process(strlit "msg")msg/\Yht process msg te/\ Ya2 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc7 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YNj process tx log address/\ Yao process msg 152 first/\Yao process msg 160 ak/\ Yej process first/\Yej process ak/\ Yn process hpP/\w2n msg+176<=w2n first/\w2n first+88<=w2n ak/\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeZV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJs start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd1g input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd65 input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfC val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeYw wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBg call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7u wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDl wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2B wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yht process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
destruct(YcxX input ctxt s0 k call msg lower D Full U P Time Msg)as(tab&ak&stop&S152&S160&WBase&WLow&WGap&Old&New).
assert(Etab:tab=first).
{ destruct S152 as(_&C1);destruct First as(_&C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks&ns&ord&half&_&_&EmptyAa&_).
destruct New as(Hstop&_& (AkLo&AkHi) & (ks2&ns2&ord2&half2&_&_&EmptyAk&_)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold Yn in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->Yj process msg off=Yj call msg off).
{ intros off Lo0;unfold Yj;rewrite Keep;[reflexivity|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->Yej call t ->Yej process t).
{ intros t Fit0 E0;unfold Yej,Yj in*;rewrite Keep;[exact E0|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(YaP _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold Yj in*;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import Qfp QaC.
  Import SiteTracker QaM QaI Qhx Qcf QhF QaP Qam QaD Qanb Qaj QJ QY QcW QbJ QaH.
Example child_tail_shapes:YaA=Seq panLang.Skip(Seq preparation prepared) /\ prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq Yq9 Yce)) /\ FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
  Theorem YebV {F}(after t:state 64 F)ret rec:code after=Yi ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(YaA,after)=(Some(panSem.Return ret),t) -> (exists r u,evaluate(preparation,after)=(Some r,u)) \/exists t1 launch last,evaluate(preparation,after)=(None,t1) /\ reached YaA after Yce launch/\evaluate(Yce,launch)=(Some(panSem.Return ret),last) /\ (forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1/\memaddrs launch=memaddrs t1/\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1&Sh2&Fsnap).
pose proof(eq_rect _(fun q=>reached YaA after q after)(reached_root YaA after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Run)as(a0&Skip0&Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as<-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(YMz after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached YaA after q t1)R2 _ Sh2)as R2'.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Run1)as(a1&Skip1&Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as<-.
destruct(Ydqd _ _ _ _ _ t1 t ret Run2)as(b&ls&rt&v&mid&last&En&G&Edge&Tail&Et).
pose proof(reached_child _ _ _ _ _ _ R3(Yur _ _ _ _ Edge))as R4.
destruct En as(vs&Args&L&_).
pose proof(Ypw _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(YfC v Shp)as(w0&Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY|++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd&_&Bb&_).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>YaE _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch&St&Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(YfK(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(YbS _ _ _ _ _ _ Ea Ew St)as(_&_&Keep).
destruct(Ybl _ _ _ _ St)as(_&Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds&_&Bs&_).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.
  End Q5G.
Module Qb0q.
Import Qjj QbA Qct QZ Qem.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT Qha Qg0 Qcv Qdi Qau Qar QaL Qbh QaC Qa7 QdG.
Local Opaque Yi guestAst evaluate.
  Definition YUC {F}(s t:state 64 F)(r:table_instance):=forall b len x,YV r b len ->YA b len x ->memory t x=memory s x.
Lemma YebW {F}(s:state 64 F)hp r:YaC s hp r ->YC0 s(Yq r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&Shape).
assert(LH:exists pos next,YdT s tab ks ns ord pos size(8*lanes)(2*half) /\Ydt s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay&Head&_)|(pos&next& ((Lay&Head) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos&next&Lay&Head).
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YC0,YPF;cbn[Yq];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma YebX {F}(s:state 64 F)hp h q r:YaC s hp q ->Ybj s h r ->Yq q=Yq r ->q=r.
Proof. intros A B E;rewrite<-(YebW s hp q A),<-(Yrl s h r B);now rewrite E. Qed.
  Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\Yj s msg off=Word(Yq r).
    Lemma YebY(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small k)by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A)a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r/\YC0 s(Yq r)=r/\ w2n(Yq r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma YebZ {F}(s:state 64 F)msg hp owns L warm r:List.Forall2(YaU s msg)message_access_rows warm ->Yd1 s hp owns L ->(forall q,List.In q warm ->List.In q L) ->tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off&Off&Wslot) &Rd&_).
assert(Wm:exists q,List.In q warm/\Yq q=Yq r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(Yj s msg 152=Word(Yq y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(Yj s msg 160=Word(Yq y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q&Iq&Eq).
pose proof(YebW s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma Yeba {F}(s t:state 64 F)msg r:tracked s msg r ->YUC s t r ->(forall off,off=152 \/off=160 ->Yj t msg off=Yj s msg off) ->tracked t msg r.
Proof.
intros((off&Off&W) &Rd&Lo)Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->Yj t(Yq r)o=Yj s(Yq r)o).
{ intros o Ho;unfold Yj;apply(Kept(Yq r)88);[unfold YV,YIS,Yth;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold YA;rewrite YebY by lia;lia. }
rewrite<-Rd at 2;unfold YC0,YPF;rewrite !Cell by lia;reflexivity.
Qed.
  Theorem Yebb {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret r:YaV s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcJ key(record_key_size row)a ->exists b len,owns b len/\YA b len a) ->tracked s msg r ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YUC s t r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(YebZ s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\List.In item(old++fresh) /\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(Ybo _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(Ybo _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre&item&post&ListEq&Iitem& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:Yq r<>Yq item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _(Yq r)Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(YcxU s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Qb0q.
Module Qb0r.
Import Qat QbC QaC Qar QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Import Parameters.
Import QG Qak Qaj QQ QY Qgj QgK QaX Qae.
Import SourceSemantics.
Import Qac Qah Qbk QaT.
Import lemmas.
Import Qaw QZ Qax Qan Qdh QgU QaD Qgb QbX Qab Qay Qau Qce Qfq QbM Qa0 Qa7 Qct.
Import alignment.
Import Qg5 Qhu QcQ QlB.
Import Qh8 Qhl Qbl Qbc Q6h Qbf Qd8 QcW QbJ QQv Q9J Qa9 QP2 QjH QUq Qhk QFo QC7 QQb QAn QA5 QZf QacU.
Import Qcv Qau Qdi Qha Qez Qqa QbM QbA QhH Qbb Qb0q.
  Lemma Yebc {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,YC0,YPF,Yj;rewrite E;exact(fun T=>T). Qed.
Lemma Yebd {F}(s:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->exists hp,Yn s hp/\YaC s hp r/\Yau owns r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Tr.
pose proof(YebZ s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma Yebe {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:YaV s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 -> (forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->YUC s t r.
Proof.
intros G Tr O Out;destruct(Yebd s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold YA in C;[right|left];lia.
Qed.
Lemma Yebf {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) -> (forall hp,Yn s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YUC s t r.
Proof.
intros G Tr O Low;destruct(Yebd s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydn s hp r b len Rd Sg)as(Lo&Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold YA in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma Yebg {F}(s t:state 64 F)msg r:tracked s msg r ->YUC s t r ->w2n msg+176<=dimword 64 ->(forall a,YA msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(Yeba s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold Yj;apply Msg;unfold YA;rewrite YebY by lia;lia.
Qed.
Lemma Yebh {F}(s:state 64 F)bs tx msg fence first owns:YaV s bs tx msg fence first owns ->w2n msg+176<=dimword 64/\w2n tx+72<=w2n msg.
Proof. intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&_);pose proof(w2n_lt first);lia. Qed.
Lemma Yebi {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row key name r:mapped s ->YaV s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcJ key(record_key_size row)a ->exists b len,owns b len/\YA b len a) ->tracked s msg r ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YUC s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yebb en fin bs tx msg fence first owns transaction_fields row(Yq item)key(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yebj {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)addr ret r:mapped s ->YaV s bs tx msg fence first owns ->w2n addr+20<=dimword 64 -> (forall a,YcJ addr 20 a ->exists b len,owns b len/\YA b len a) ->Ya s(strlit "addr")addr ->tracked s msg r ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YUC s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yq item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yebb en fin bs tx msg fence first owns block_fields row(Yq item)addr(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yebk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:mapped s ->YaV s bs tx msg fence first owns ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->tracked s msg r ->evaluate(Yd5 40 "k",s)=(None,t) ->YUC s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(Yebi s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Tr Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YA;rewrite(Yov addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem Yebl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret r:let buf:=YD bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->tracked s msg r ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YUC s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(Yebh s bs tx msg fence first owns G)as(MsgFit&MsgAbove).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd3W s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(Yebc s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd3V entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;assert(Kz:YUC entry z r)by(apply(Yebe entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));intros a Hor;apply Around;destruct Hor;[left|right];lia);assert(Tz:tracked z msg r)by(apply(Yebg entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold YA in C;lia)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(Yebk u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Tu Write)as Km.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma Yebm input ctxt s0 k sys en last lower bs tx msg fence first(owns:word 64->N->Prop)rv h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yn en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in Hh,Hp;rewrite Hh in Hp;injection Hp as<-.
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem Yebn input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->tracked en msg r ->YUC en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(Yebf en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto|].
intros h Hh;exact(Yebm input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma Yebo {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r -> (forall hp,Yn s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YUC s t r.
Proof.
intros G Tr Low;destruct(Yebd s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydn s hp r b len Rd Sg)as(Lo&Hi).
unfold YA in C;apply(Low hp H);lia.
Qed.
Lemma Yebp {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)r:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->tracked s msg r ->YUC s t r ->(forall a,YIp owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(Yebg s t msg r Tr K(proj1(Yebh s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem Yebq input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->tracked st msg r ->YUC st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yl last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yebj en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(Yebp en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yl before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yebn input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
Theorem Yebr input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YUC ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yl mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yebi mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(Yebp mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ylg dispatch msg a \/YOp start bs a).
assert(Obs:forall a,protected a ->YIp owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YUC after result r).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yl result)x=memory after x);now rewrite Hit]].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yl m)msg r);rewrite Fm;exact Ta).
pose proof(Yebi m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(Yebp m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yebq input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yd7F input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yl result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yl m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yebg after result msg r Ta K5(proj1(Yebh _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YUC result lookup r).
{ apply(Yebo result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yebg result lookup msg r Tr5 K6(proj1(Yebh _ _ _ _ _ _ _ Gr)));intros a C;unfold YA in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yebl lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yl ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yl mark)x=memory ex x);now rewrite Entry.
Qed.
End Qb0r.
Module Q68.
Import Base.
Import words alignment.
Import panSem.
Import Qct QFU Qon Qar Qau Qa7.
Open Scope N_scope.
Theorem Yebs hp row key lanes:aligned 3 key ->Yav row<=8*lanes ->w2n key+8*lanes<=w2n hp ->Yau(fun b len=>b=key/\len=8*lanes)row ->let a:=table_arrays_at row in YpJ(Yq row)hp(array_keys a)(array_nodes a)(array_order a) (Yc9 a)(table_stride row)key(Yav row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+Yav row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,YcJ key(Yav row)a ->w2n key<=w2n a/\w2n a+8<=w2n key+8*lanes).
{ intros a(j&J& ->);rewrite(Yov key(Yav row)j Width J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,YV row b len ->YcJ key(Yav row)a ->Ywp a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low&High).
pose proof(Apart key(8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold YU in Sep;unfold Ywp;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+pose proof(Apart key(8*lanes) (array_keys(table_arrays_at row)) ((Yc9(table_arrays_at row)+1)*table_stride row) (conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold YU in Sep;lia.
+intros a WordAt.
exact(conj(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt) (conj(Away _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))WordAt) (conj(Away _ _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt) (Away _ _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End Q68.
Module QPD.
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
Import lemmas.
Import QN QT Qae Qad QQ Qaj Qab QJ QWj Q68 QrW QcI Qau Qar Qp6 QaD QiQ QZ QU.
Local Opaque Yi guestAst evaluate.
Example warm_address_facts:Yh guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set") [panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma Yebt {F}(x:state 64 F)g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->Yj x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
  Theorem Yebu {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yav r'=Yav r/\table_stride r'=table_stride r/\YaR t stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)r ->YA base bytes cell ->memory t cell=memory s cell) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(Yebt s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaR e2 hp r)by exact(Yid s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Yebs hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(YeZc e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold Yn;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(Yid z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(Yk7 e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3(proj1(YfH _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem Yebv {F}(x y:state 64 F)(arg:exp 64)child r hp a:mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yq r) ->YaR x hp r ->Yn x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yav r'=Yav r/\table_stride r'=table_stride r/\YaR y stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)r ->YA base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b&ls&rt&v&z&En&Body& ->).
destruct(Yds x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)as(a' & -> &Ea' &Ha).
rewrite Ea in Ea';injection Ea' as<-.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yebu e z child r hp a v M Ev Slot Ha(Yid x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)as(stop&r' &Pt&At&Span&E1&E2&E3&Tr' &ApT&Keep&Dm&Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(Yid z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import QjI QkU.
  Lemma Yebw {F}(s:state 64 F)h0 r a:YaR s h0 r ->w2n h0<=w2n a ->Yau(fun b len=>b=a/\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(Yjf s h0 r c k Tr Sg);unfold YU;lia. Qed.
  Theorem Yebx {F}(x y:state 64 F)(arg:exp 64)child r h0 h1:mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yj x child 168=Word(Yq r) ->YaR x h0 r ->aligned 3 h0 ->Yn x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n Yy ->Yav r<=24 ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n h1<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yav r'=Yav r/\table_stride r'=table_stride r/\YaR y stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->Yau X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->Yau(fun c k=>c=base/\k=bytes)r ->YA base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(Yebv x y arg child r h1 h0 M Ea Ev Slot(Yrr x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit(Yebw x h0 r h0 Tr(N.le_refl _))Call).
Qed.
  End QPD.
Module Qb0s.
Import QaC Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT QaK.
Import lemmas.
Import QZ QgU QbX Qab Qbh Qau Qfq Qa7 Qct Qar.
Import alignment.
Import Qdi QY5 Qha Qao Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qfp.
Import FrameIterationWork Qfx.
Import QTO Qf1.
Import asm.
Import QbJ QaZ QqB Qbb Q5V.
Import ffi.
Import QyQ Qer Qvv Qa6 Qa3 Qa5 QhK Qdu QFK Qxe QWs QaMx.
Import QcI Qfj Qcv Qb0q Qb0r.
  Import Qavk.
Lemma Yeby {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->YaR s h r ->Yj s msg off=Word(Yq r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(Yrl s h r(proj1 Tr))|]].
destruct r as[tab size lanes[ks ns ord half]];destruct Tr as((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&_)) &_).
cbn[Yq table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.
Lemma Yebz {F}(s:state 64 F)msg items rest aa ak:List.Forall2(YaU s msg)message_access_rows items ->List.NoDup(map Yq(rest++items)) ->Yj s msg 152=Word aa ->Yj s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(Yj s msg 152=Word(Yq x))in X;change(Yj s msg 160=Word(Yq y))in Y.
rewrite X in A;rewrite Y in K;injection A as<-;injection K as<-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map Yq[x;y])).
{ clear - ND;induction(map Yq rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem Yec0 {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaR s h r ->Yj s msg 160=Word(Yq r) ->YaR t h r/\Yj t msg 160=Word(Yq r) /\YaV t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(YeEA s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)as(hp&old&fresh&warm&H&Block&Fresh&Warm&Gr&ND&Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(Yeby s h r msg 160(or_intror eq_refl)Tr AK)as Track.
pose proof(YebZ s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(Yebz s msg warm(old++fresh)tab(Yq r)Warm ND AA AK)as Ne.
destruct(Yd6T s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)as(_&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YeM s t h r Tr Dom Byte(fun b len a=>Peer r b len a(Sub r In)Ne))|split;[|exact Gt]].
pose proof(Yebh s bs tx msg fence first owns G)as(Mf&_).
pose proof G as(h0&old0&fresh0&warm0&H0&A&Limit&BsF&TxF&Fence&Top&Further&_).
unfold Yj;rewrite(Keep fence(w2n first-w2n fence)_ Reg);[exact AK|].
unfold YA;rewrite Yo by lia;lia.
Qed.
End Qb0s.
Module Q6O.
Import QaC QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU QaS ProtectedGlobal Qav.
Import Parameters.
Import QG QQ QY Qgj QgK QaX Qae Qad QbH.
Import SourceSemantics.
Import Qac Qah QaT QaK.
Import lemmas.
Import Qaw QZ Qan QgU Qcr QbX Qab Qau Qfq QbM Qa7 Qct Qar.
Import alignment.
Import QbA Qcg QcQ Qa9 Qdi QbS QY5 QacG QEv Qha QacK Qhk Qbn QlZ QacL Q67 QacO QacQ QacR Qcc Qao QkV Q12 QNC Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qfp.
Import FrameIterationWork Qfx.
Import QTO Qf1.
Import asm.
Import QbJ QNP Qo4 QjD Qxi QaZ QqB Qbb Qbf QacH.
Import ffi.
Import QyQ Qer Qvv Qa6 Qa3 Qa5 Qa2 Qcl QbD QhK Qdu QcY QEj QFK Qxe QWs Qkk QaMx Qac6.
Import Q5R QZf Q7l QDf Qoo QcI Qfj QkU QjI QbM Qfa Qfm Qcr QaS QbS QPD Qb0q Qb0r.
  Import Qb0s.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma Yec1 {F}(s:state 64 F)h r msg:YaR s h r ->Yj s msg selected=Word(Yq r) ->tracked s msg r.
Proof. exact(Yeby s h r msg selected selected_access). Qed.
Lemma YHk {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma Yec2(msg:word 64)off:w2n msg+176<=dimword 64 ->List.In off[104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !YebY in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yec3 {F}(s t:state 64 F)bs tx msg fence first owns r:YaV s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) -> (forall hp,Yn s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YUC s t r.
Proof.
intros G Tr Reg Low;pose proof(Yebh s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
destruct(Yebd s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydn s hp r b len Rd Sg)as(Lo&Hi).
unfold YA in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite YebY in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma Yec4 {F}(s t:state 64 F)bs tx msg fence first owns hp:YaV s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->Yj t msg selected=Yj s msg selected.
Proof.
intros G H Obl;pose proof(Yebh s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
unfold Yj;apply Obl;[rewrite YebY by lia;lia|intros off In;exact(Yec2 msg off Fit In)].
Qed.
Theorem Yec5 {F}(en s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop)r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en Yo6 s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yo6,s)=(None,t) ->tracked s msg r ->YUC s t r/\Yj t msg selected=Yj s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbP k _(YbL k 0)Yo6 Checks s t _(YJ _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(Yec3 s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yec4 s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem Yec6 {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv r:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en YfZ s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->YUC s t r/\Yj t msg selected=Yj s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbP k _(YbL k 6)YfZ Checks s t _(YJ _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yea YfZ s(Ynj a(memory s a))YfZ).
{ refine(Yzj _ _ _(YxQ a(memory s a))Y25 _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I). }
split;[apply(Yec3 s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(Yec4 s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma Yec7 {F}(u v:state 64 F)child fee:YH child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6R fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&Gl&Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yec8 {F}(copied last:state 64 F)child tab(key stop:word 64)bs tx msg fence first(owns:word 64->N->Prop)(h:word 64)r:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->YaR copied h r ->Yj copied msg selected=Word(Yq r) ->w2n h<=w2n key ->(selected=152 ->Yav r<=24) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ exists top r',YaR warmed top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj warmed msg selected=Word(Yq r) /\forall hp,Yn warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>YaR s h r/\Yj s msg selected=Word(Yq r) /\forall hp,Yn s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',YaR s top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj s msg selected=Word(Yq r) /\forall hp,Yn s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,Yn copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1&o&f&w&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hp,H1;rewrite Hp in H1;injection H1 as<-;pose proof(Bounds _ _ Room);lia. }
refine(Yd6n copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(YeM copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+unfold Yj;rewrite Mem;exact W.
+intros hp Hp;apply Heap0;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs&Ws&Hs).
destruct(Yec7 s t child fee Fr Ms Es Fee)as(Low&Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom&_&Byte&_).
pose proof Gs as(h1&o&f&w&H1&_&L1&_&_&_&Top&First&_).
pose proof(Hs h1 H1)as Hh;change(w2n Yy)with scratchStart in L1.
split;[|split].
+apply(YeM s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(Yjf s h r b len Trs Sg);unfold YA in C;lia.
+unfold Yj;rewrite Low;[exact Ws|].
pose proof(Yebh s bs tx msg fence first owns Gs)as(MF&_);rewrite YebY by lia;lia.
+intros hp Hp;apply Hs;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs&Ws&Hs).
destruct selected_access as[Chosen|Chosen].
+unfold after;rewrite Chosen in*.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1&o&f&w&H1&A1&L1&BsFit&TxFit&Fence&Top&First&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds _ _ Room)as(_&_&KeyTop).
pose proof(Yrr s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:Yj s child 168=Word(Yq r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(Yebx s t(Var Local(strlit "daddr"))child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia)L1(Bytes eq_refl)Warm)as(top&r' &Pt&_&_&E1&E2&_&Tr' &_&Frame&_&_&_).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
*assert(Trk2:tracked s msg r)by(apply(Yeby s h r msg 152(or_introl eq_refl)Trs);rewrite<-Et;exact Vs).
destruct(Yebd s bs tx msg fence first owns r Gs Trk2)as(hp&_&_&Ap).
pose proof(Bounds _ _ Reg)as(Fb&Fl&Ft).
pose proof(Yebh s bs tx msg fence first owns Gs)as(MF&_).
unfold Yj;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->)Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold YA;rewrite YebY by lia;lia.
*intros hp Hp;unfold Yn in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+unfold after;rewrite Chosen in*.
destruct(Yec0 s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs Bs Tx Reg Fit Query Warm Trs Ws)as(Tt&SlotT&Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top&o&f&w&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
unfold Yn in H,Pt;rewrite H in Pt;injection Pt as<-;pose proof(Limits _ _ Room);lia.
- intros s(Trs&Ws&Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma Yec9:check_marks[] (Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YecA:Yg2(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma YyP:excludes_site YmN YmT(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem YecB input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\ YaV post bs tx msg fence first owns/\YUC warmed post r/\Yj post msg selected=Yj warmed msg selected/\ (forall low,YaK low(globals warmed) ->YaK low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yebh warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yebr input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call Tr)as Ks;destruct(Yd7b input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaK low(globals ex) ->YaK low(globals ef))by(intros low L;exact(YhV _ ex ef low val(proj1 Mw)Yec9 YecA YyP L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yj;apply Wd;left;unfold YA;rewrite YebY by lia;lia.
Qed.
Theorem YecC input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq gate child msg ->evaluate(YfI,gate)=(YdK false rv,ended) ->YaR gate h r ->Yj gate msg selected=Word(Yq r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yav r<=24) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaR u top r' ->Yq r'=Yq r ->Yav r'=Yav r ->Yj u msg selected=Word(Yq r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(Yec1 u top r' msg Tu);rewrite E1;exact Wu).
destruct(Yec6 start en u ended lower child bs tx msg fence first base rv r' M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(YeM u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yebh gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YHk _ _ _ _ Where)as Bc.
assert(Trc:YaR copied h r).
{ apply(YeM gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjf gate h r b len Trg Sg);unfold YA in C;lia. }
assert(Wc2:Yj copied msg selected=Word(Yq r)).
{ unfold Yj;rewrite Around;[exact Wg|left;rewrite YebY by lia;lia]. }
destruct(Yec8 copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(Yec1 warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(YecB input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaR post top r1)by(apply(YeM warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yj post msg selected=Word(Yq r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(Yec1 post top r1 msg Trp);rewrite E1;exact Wp).
destruct(Yec5 en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaR z top r1)by(apply(YeM post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yj z msg selected=Word(Yq r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaV end_arm bs tx msg fence first base).
{ change(YaV(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YBW z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yl end_arm=Yl z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaR end_arm top r1).
{ apply(YeM z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yj end_arm msg selected=Word(Yq r))by(change(Yj(Yl end_arm)msg selected=Word(Yq r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yl end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem YecD input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->YaR en h r ->Yj en msg selected=Word(Yq r) ->Yn en h ->(selected=152 ->Yav r<=24) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yl ex=Yl en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaR ex h r).
{ apply(YeM en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(Yec1 ex h r msg Trx);change(Yj(Yl ex)msg selected=Word(Yq r));rewrite SFx;exact W).
pose proof(Yebr input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaR ef h r)by exact(YeM ex ef h r Trx Dom Byte Ks).
assert(Hx:YaK(w2n h)(globals ex)).
{ change(YaK(w2n h)(globals(Yl ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(YhV _ ex ef(w2n h)val(proj1 Mx)Yec9 YecA YyP Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yl gate=Yl ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaR gate h r).
{ apply(YeM ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yj gate msg selected=Word(Yq r)).
{ unfold Yj;rewrite Obs;[exact W|left;unfold YA;rewrite YebY by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yl gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(YecC input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yl ended=Yl z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(YeM z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yj(Yl ended)msg selected=Word(Yq r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yl ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q6O.
Module Q8P.
Import QDf Qbs QaC QaI QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qgj QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK.
Import lemmas.
Import Qaw QZ Qan QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbA QbJ Qr3 QAn QcQ QmW Qfp Qfx QxD Qdj Qbn Qach QlZ QAL Qcc Qkk Qa9.
Import extra.
Import option.
Import Qap QaA QbY Qao QaP Qat QtL Qdg.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Qazr QxD QAL Qgg Qcc QcI Qfj Q6O.
  Lemma YecE {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 152=Word tab ->Yej s tab ->exists hp q,Yn s hp/\YaR s hp q/\Yq q=tab/\Yav q<=24.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_&S0) &Size&_);change(Yj s msg 152=Word(Yq y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base&W&St&C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(YKF _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma YecF {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yj s msg 160=Word tab ->Yej s tab ->exists hp q,Yn s hp/\YaR s hp q/\Yq q=tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
destruct(Ybo s msg message_access_rows warm(Build_record_table 160 52 56 4)Warm(or_intror(or_introl eq_refl)))as(pre&item&post&Formula& (Cell&Width&Stride)).
destruct Cell as(_&W);change(Yj s msg 160=Word(Yq item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base&Wide&St&C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(YKF _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import QC7.
Theorem YecG selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->YaR s h r ->Yj s msg selected=Word(Yq r) ->Yn s h ->(selected=152 ->Yav r<=24) ->evaluate(preparation,s)=(None,t1) ->Yc7 t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaR t1 top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj t1 msg selected=Word(Yq r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(YaD YF preparation s)as(j&Wk).
destruct(YCs s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd30 s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(YeM s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yj;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(YeZb s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime.
destruct(evaluate(YaA,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:YgA dispatch(child+n2w 168)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaR dispatch h r).
{ apply(YeM s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yj dispatch msg selected=Word(Yq r))by(unfold Yj;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(YecD selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(Yd7d input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd30 ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(YeM ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yj;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
  End Q8P.
Module Q9V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import QazJ Qcc QbL Qee QzT QZ QQ QaI Qcf QT QN Qaz QDp Qaj Qab QJ QaD.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Theorem YecH {F}(x y:state 64 F)child rec:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd4 child ->empty_word x -> (Yko x child \/exists m,Yj x child 112=Word m/\YdDb y x m) ->evaluate(start_call,x)=(None,y) ->YeYG x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),Yap6 in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m&Ptr&C)].
- exact(YeYF en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(YdDc y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm&Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byt&_).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(YeYC en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
      Lemma YecI {F}(launch t:state 64 F)ret:evaluate(Yce,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(YpA,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(YaE start_call YpA launch t ret eq_refl Run). Qed.
End Q9V.
Module Q8X.
Import QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QU.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ Qfp Qfx.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaI QJ Qfp QbJ.
Import alist.
Import QG.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCX Qfx.
  Lemma YecJ {F}(o:state 64 F)body ls rt:code o=Yi ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->body=YfJ/\exists msg,Ya o(strlit "msg")msg.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(YfJ,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(w& ->);exists w;exact V.
Qed.
  End Q8X.
Module Q9W.
Import QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qaj QaV QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ QdR Qfp.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QcB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qaq QcB QaI QG Qaj.
Import asm.
Import QbJ QU QaV.
Import QdR QaX QcB.
Local Opaque Yi guestAst.
  Theorem YecK {F} mark fn body arg sites(start en:state 64 F):YbRr mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygd _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRn in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUw fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|reflexivity]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  End Q9W.
Module Qb0t.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc0 QaK Qbl Qo4 Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qg9 Qd0 Qaf QY QjD QdR QaRM Qxq QcQ QaX Qwo Qai QAn QaYT Qfl QjJ Qan QcG QMd Qah Qaw QTy QaNq QaYG QaYV QaYW.
Import SourceSemantics.
Local Opaque guestAst.
Import Q6r QjB.
Theorem YecL input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\follows_route YHh YlY ready YhN wrapper/\Yl ready=Yl codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yto st owner ct ce/\YRT st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Yto fin owner ct ce ->Yto lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YFP fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YFP lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YRT fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YRT lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(YctQ start wrapper(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
destruct(ProofBatch0049.Qxq.YcaQ start sys mid mark after target M B Root New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YJ _ _(proj1 M)_ _ Root). }
destruct(Ycu2 _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YOg _ _ _ _ _ Path).
destruct(YcuD start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YBE done_ owner ct ce cr).
{ apply(YcaO second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Ylf;lia|cbv[cr record_offset];lia|change(Yao(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YBE(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcPi start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(Ycu6 start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc0.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(YcuR input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yao second base 8 src)by(change(Yao(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YIs second h src 20 24).
{ change(YIs(Yl second)h src 20 24);rewrite Frame;change(YIs after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(YcuS second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YIs second frontier src 20 24)by(change(YIs(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTU second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YCk _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydi second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Yto(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yl result)f);rewrite FinalFrame;exact Hf.
++change(YFP(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YRT result base src cur ct ce)by(change(YRT(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YcuP result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
Theorem YecM input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\follows_route YHh YlY ready YhN wrapper/\Yl ready=Yl codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Yto st owner ct ce/\YRT st owner tab cur ct ce/\ (forall limit,w2n limit<=w2n owner ->Ycz sys limit ->Ycz st limit) /\ (Yto fin owner ct ce ->Yto lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YFP fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YFP lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YRT fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YRT lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(YecL input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&tab&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&TargetSys&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17(split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs&bt&_&_&Low&Gap&Fit&_);assert(112<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qb0t.
Module Qb0u.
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
Import QG QN QT QJ QQ Qac Qad Qae Qca QaT QaK Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qc5 QcQ QaX Qag Qai QjH Qah Qaf QaW.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qhu QlB QaNn QcG Qqa QTy Qg5 Qyj.
Theorem YecN input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ycz st limit ->w2n limit<=w2n owner ->YRT st owner tab hp ct ce ->Yn st hp ->w2n hp<=w2n Yy ->YRT t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&block&B&Slot&Low&Gap&Fit&All).
assert(Empty:YAD st limit block 20 24 YA5)by(first[exact All|exact(proj1 All)]).
destruct(Yqj block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- change(YRT(Yl t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yao en bs 72 block)by(change(Yao(Yl en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:YAD en limit block 20 24 YA5)by(change(YAD(Yl en)limit block 20 24 YA5);rewrite Fr;exact Empty).
destruct(YcTI en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G&_).
assert(Re:YRT en owner tab hp ct ce)by(change(YRT(Yl en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(YcPg en fin bs block limit 20 24 v Me Be Se Te Read)as(_&_&Keep).
assert(Rf:YRT fin owner tab hp ct ce)by(apply(YcuP en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:YRT before owner tab hp ct ce)by(change(YRT(Yl before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:Yn before hp)by(change(Yn(Yl before)hp);rewrite Next;change(Yn fin hp);unfold Yn;rewrite G;change(Yn(Yl en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycv6 input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older);rewrite Bb in Bo;injection Bo as<-.
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
change(YRT(Yl t)owner tab hp ct ce);rewrite Eq;change(YRT last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
apply(YcuP before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,before)C eq_refl _ _ End).
+intros a Lo Room _;apply(YkD before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End Qb0u.
Module Qb0v.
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
Import QG QN QT QJ QQ Qac Qad Qae Qca QaT QaK Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qc5 QcQ QaX Qai QjH QaS Qfl QMd Qah QaW.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qaa QaZN Qhu QlB QaNn QcG.
Theorem YecO input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ycz st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->Yto st owner ct ce ->YaK(w2n hp)(globals st) ->Yto t owner ct ce/\exists bs tab cur,Yn t cur/\w2n hp<=w2n cur<=w2n Yy/\YFP t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R(base&Ptr&Floor&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&tab&B&Slot&Low&Before&Fit&All).
assert(Empty:YAD st limit tab 20 24 YA5)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:YFP st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(Yqj block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- split;[change(Yto(Yl t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(Yn(Yl t)base);rewrite Eq;exact Ptr|split;[lia|change(YFP(Yl t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yao en bs 72 tab)by(change(Yao(Yl en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:YAD en limit tab 20 24 YA5)by(change(YAD(Yl en)limit tab 20 24 YA5);rewrite Fr;exact Empty).
destruct(YcTI en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G&Lt).
assert(Re:Yto en owner ct ce)by(change(Yto(Yl en)owner ct ce);rewrite Fr;exact R).
assert(O:YcRc en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite Yo by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(YcRd en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:Yto before owner ct ce)by(change(Yto(Yl before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:YFP before limit bs tab)by(change(YFP(Yl before)limit bs tab);rewrite Next;exact Lt).
assert(H:Yn before base)by(change(Yn(Yl before)base);rewrite Next;change(Yn fin base);unfold Yn;rewrite G;change(Yn(Yl en)base);rewrite Fr;exact Ptr).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(Ycv6 input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older).
rewrite(proj1 Lb)in Bo;injection Bo as<-.
pose proof(Ycv9 input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia)ltac:(lia)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Prev Saved End ltac:(lia))as Rlast.
destruct(Ycx3 input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia)Lb Prev Saved End ltac:(lia))as(h&Hp&Bounds&Final).
split;[change(Yto(Yl t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(Yn(Yl t)h);rewrite Eq;exact Hp|split;[lia|change(YFP(Yl t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End Qb0v.
Module Qb0w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qar Qf9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl QdG.
Import lemmas.
Import panLang.
Import Qf9.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QMd Qbb Qmc QaYY Q9r.
Lemma YecP {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64) (owns:word 64->N->Prop):YdT s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp -> (forall b len,owns b len ->w2n hp<=w2n b) ->Ywa owns tab stride ks ns ord cap.
Proof.
intros((_&Nend&_) &Gap&Kend&_)End Above b len Own;specialize(Above _ _ Own).
unfold YoF;repeat split;right;lia.
Qed.
Lemma YecQ {F}(s:state 64 F)hp bs tab(owns:word 64->N->Prop):YFP s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->YyY s hp bs tab owns.
Proof.
intros(B&S&Low&Gap&Fit&Shape)Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_)|(ks&ns&ord&half&pos&next&Ready&Props)].
+left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(YecP s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_&_&_&_&_&_&End);exact(YecP s _ _ _ _ _ _ _ _ hp owns(proj1(proj1 Ready))End Above).
Qed.
Theorem YecR {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yto s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YFP s limit bs bt ->w2n limit<=w2n buf ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YFP t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(YcTR t limit bs bt owns).
exact(YcuX s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End(YecQ s limit bs bt owns Layout(fun b n A=>A))Before ltac:(unfold owns;lia)Run).
Qed.
End Qb0w.
Module QYF.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qby Qgj QgK QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG Qfl.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QgU Qan Qby QbX QdT QdR QMd QPP Qfl QjD QaYN QuJ Qab Qb0t QTy QaYZ Qb0u Qb0v Qb0w QQv.
Theorem YecS input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhN wrapper ->lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists sys ready,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\follows_route YHh YlY ready YhN wrapper/\ ((exists bs bt buf owner addr ct ce limit next,Yn ready next/\w2n next<=w2n Yy/\w2n limit<=w2n next/\(w2n buf+64<=w2n owner/\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\ YFP ready buf bs bt/\YRT ready owner addr limit ct ce/\(Yto ready owner ct ce \/YcaR ready owner ct ce)) \/exists first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\YctS first sys).
Proof.
intros D start Site Cut U P.
destruct(YecM input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&limit&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&Target&Base&SysTime&Cr&Ar&Prefix&Carry&Slice&AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(Yctt input ctxt s0 k sys lower D Root ltac:(lia)U P)as(first&buf&Visit&Key&Shape&Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycts start sys M(Yab _ _ _ D)Root)as(key&base&H&Gap&Stable).
unfold Yn in H,Base;rewrite Base in H;injection H as<-.
pose proof(Stable _ _(reached_root _ _))as B;rewrite Key in B;injection B as<-.
pose proof(Prefix buf ltac:(lia)Shape)as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
pose proof(YecN input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia)U P St ltac:(lia)Ar Ptr Hi)as Rf.
assert(Credit:YaK(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(YecO input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia)U P St ltac:(lia)ltac:(lia)Limit Cr Credit)as(R&bs&bt&cur&Ph&Bounds&L).
destruct(AM cur Ph Bounds Rf)as(next&Pn&Room&A').
destruct(Slice cur buf bs bt Ph(proj2 Bounds)ltac:(lia)L)as(n&Other&_&Bl).
unfold Yn in Pn,Other;rewrite Pn in Other;injection Other as<-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b&x&_&_&Low&Gap' &Fit&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YcuZ lookup codefin next owner ct ce buf cv addr limit Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)A' Code)as Adone.
pose proof(YecR lookup codefin next owner ct ce buf cv bs bt buf Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Bl(N.le_refl _)Code)as Bdone.
destruct(Ycu9 lookup codefin next owner ct ce buf cv Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Code)as(Post&Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(Yn(Yl ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap(Stable _ _(reached_trans _ _ _ _ _ _ Ready(YdG _ _ _ _ _ Route))))|]]]].
change(YFP(Yl ready)buf bs bt/\YRT(Yl ready)owner addr limit ct ce/\(Yto(Yl ready)owner ct ce \/YcaR(Yl ready)owner ct ce));rewrite Frame;auto.
Qed.
End QYF.
Module Q9X.
Import QDf QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qbt.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaK.
Import lemmas.
Import QZ.
Import alignment.
Import QmW Qfp Qfx.
Import extra.
Import option.
Import Qdg.
Import asm.
Import list.
Import alist.
Import Qb0q.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI.
Import asm.
Import QaX QZ Qbt.
Import Parameters.
Import lemmas.
Import extra.
Import option.
Import SourceSemantics.
Import QaK.
Import alignment.
Import QmW Qbt QDf Qdg QaK Qb0q.
Local Opaque Yi guestAst.
  Definition YecT {F}(s:state 64 F)(msg bs te tab ak:word 64):=Yht s msg te/\Yao s msg 152 tab/\Yao s msg 160 ak/\ Yej s tab/\Yej s ak/\Ygk s msg bs.
Lemma YecU {F}(s t:state 64 F)msg bs te tab ak(h:word 64):YecT s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->YecT t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->Yj t b off=Yj s b off).
{ intros b off B;unfold Yj;apply Keep;rewrite YebY by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold Yej in*;rewrite Cell by lia;exact E1|].
split;[unfold Yej in*;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma YecV {F}(s t:state 64 F)msg bs te tab ak:YecT s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->YecT t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))Mem Dm.
unfold YecT,Yht,Yao,Yej,Ygk,Yj in*;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma YecW {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]YdO s q t ->t=s.
Proof.
intros(b&u&Db&Run&b2&u2&Db2&Run2&_& ->).
rewrite(proj2 YrR)in Db;cbn[descend]in Db;injection Db as<-.
rewrite(proj2 YrR)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
  End Q9X.
Module Qb0x.
Import Qbs Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import QbC QbJ.
Definition YecX {F}(s:state 64 F)bo:=exists bs pl rows n arr,sourceBase<=w2n bs/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YGD s bs pl rows n bo arr/\ w2n YG<=w2n bs/\w2n bs+80<=w2n(YD bs) /\w2n(YD bs)+64<=w2n bo.
End Qb0x.
Module Qb0y.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgj QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qb2 QdT Qdz Qab QfG Qau Qce Qfq QbC Qb0x.
Theorem YecY input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\YecX first bo/\ (first=sys \/Y2N Yk3 b Yoh first sys).
Proof.
intros D start Sys Cut U P.
destruct(YcxJ input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(YmX input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(YcxS b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&Bs&_&_&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&Fields&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qb0y.
Module QKQ.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaI QG.
Import asm.
Import QbJ QhK QaN QdR QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Import asm.
Import QbJ QhK QaN QbE Qav Qdt QdR QaX Qbo.
  Fixpoint psize(p:prog 64):nat:=match p with|Seq a b|If _ a b=>S(psize a+psize b) |Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a) |_=>1 end.
Definition Yrc f(b:prog 64):bool:=match FLOOKUP Yi f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],_=>true|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b|conditional_yes::r,If _ a _=>route_distinct r a|conditional_no::r,If _ _ b=>route_distinct r b|declaration_tail::r,Dec _ _ _ b=>route_distinct r b|binding_tail::r,DecCall _ _ f _ b=>Yrc f b&&route_distinct r b|_,_=>false end.
Lemma YecZ {F}(s:state 64 F)f args b1 ls1 rt1 b2 ls2 rt2:QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2/\ls1=ls2/\rt1=rt2.
Proof. intros(v1&A1&L1&_)(v2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma Yeca {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Yrc f b=false.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Yrc.
destruct(FLOOKUP Yi f)as[[ps[body r]]|];[|discriminate L].
destruct(_&&_)%bool;[injection L as ->_ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma Yecb {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma Yecc {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma Yecd {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as<-;reflexivity.
Qed.
Lemma Yece {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma Yecf {F} k sh f args q(s u1 u2:state 64 F):code s=Yi ->Yrc f q=true ->child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yeca _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1&l1&r1&v1&z1&E1&V1& ->).
destruct(L _ R2)as(b2&l2&r2&v2&z2&E2&V2& ->).
destruct(YecZ _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- &_).
rewrite V1 in V2;injection V2 as<- <-;reflexivity.
Qed.
Strategy opaque[Yrc].
Theorem Yecg {F} ds:forall p(s t1 t2:state 64 F)q,code s=Yi ->route_distinct ds p=true ->follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_& <-);destruct F2 as(_& <-);reflexivity|].
destruct F1 as(b1&u1&D1&R1&T1);destruct F2 as(b2&u2&D2&R2&T2).
rewrite D1 in D2;injection D2 as<-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as<-;cbn[route_distinct]in Dst;try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(Yecb _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(Yecc _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yece _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yece _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yecd _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yecf _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
Qed.
  Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaG YNP sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],DecCall _ _ f _ q=>YNP p&&sys_allowed f&&excludes_site YNP sys_allowed q|seq_first::r,Seq a b=>negb(YNP p) &&excludes_site YNP sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YNP p) &&excludes_site YNP sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YNP p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YNP p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YNP q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya4 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfB _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya4 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfB _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaS _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route YNP(Yh guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\YNP YhN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yech {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhN w1 ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhN w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yecg _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QKQ.
Module QN1.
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
Import QG QbE QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbJ Qo4 QjD Qr3 Qsa QdR.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbJ QU QdR QaX QbE.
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
Import QG QbE QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbJ Qo4 QjD Qr3 Qsa.
Import extra.
Import asm.
Import QdR QjD Qc0.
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
Import QG QbE QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbJ Qo4 QjD Qr3 Qsa QdR.
Import extra.
Import asm.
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
Import QG QbE QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import extra.
Import asm.
Import Qo4.
Import alist.
Import QKQ.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
  Lemma Yeci {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma Yecj {F} k sh f args q(s u:state 64 F):code s=Yi ->Yrc f q=true ->child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh/\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yeca _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::YHh.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yeck {F}(sys sc:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhN sc ->exists mid ls rt ev ef,evaluate(Qc0.fresh_tx_call,sys)=(None,mid) /\ QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt/\ evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Y6x mid/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YlY(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\ follows_route YHh YlY(set_var(strlit "code")ev(set_locals(locals mid)ef))YhN sc.
Proof.
intros C R;destruct sys_route_checked as(Chk&Dst&Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(Yh guestFn_process_unchecked_system_transaction)with(Seq Qc0.fresh_tx_call Y6x)in Route,Dst,R|-*.
destruct Route as(b1&u1&D1&R1&b2&u2&D2&R2&Rest).
cbn[descend]in D1;injection D1 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(Yeci _ _ _ _ D0 R1)as Fresh.
change Y6x with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YlY)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(YfB _ _ _ _ C R1)as Cm.
destruct(Yecj _ _ _ _ _ _ _ Cm Db R2)as(body&ls&rt&ev&ef&Ent&Run&_& ->).
assert(Eb:body=Yh guestFn_ext_code_of).
{ destruct Ent as(vs&_&L&_);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.
Lemma Yecl {F}(x:state 64 F)ls rt:code x=Yi ->QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->exists target,Ya x(strlit "target")target/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(w& ->);exists w;split;[exact V|].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
    End QN1.
Module Qb0z.
Import Qbs QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx Qao.
Import Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
  End Qb0z.
Module Qb10.
Import Qbs QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx Qao.
Import Qet.
Import extra.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qbs Qa7.
Import alignment.
Import QbJ.
Import QKQ QN1 Qb0z.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
  End Qb10.
Module Q9n.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaI QG Qaj.
Import asm.
Import QU QfQ QbN Qaf.
Import Parameters.
Import QaV QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJ QdR Qfp.
Import extra.
Import option.
Import list.
Import QcB.
Import Qfx.
Import QnK QdR Q5G.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem Yecm {F}(start x:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open x ->Ya x(strlit "msg")msg ->exists en,reached QG.entry_call start Ycl en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Ycl en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(YkQ _ _ _ _ _ A C Site eq_refl)as(s1&At1&E1).
destruct(YkQ _ _ _ _ _ B C At1 eq_refl)as(s2&At2&E2).
destruct(YkQ _ _ _ _ _ D C At2 eq_refl)as(s3&At3&E3).
destruct(YkQ _ _ _ _ _ G C At3 eq_refl)as(en&At&E).
assert(Path:reached Ycl en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQQ YbQO)en YbQO s3)in E.
inversion E;subst;match goal with R:evaluate(YbQQ,_)=(None,_) |- _=>apply YbQU in R;subst end.
unfold YbQO in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQN in E2;inversion E2;subst;unfold YbQM in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem Yecn {F} mark fn body arg sites(start en:state 64 F):YbRr mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygd _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRn in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUw fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfC v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Q9n.
Module Qb11.
Import Qbs QaC.
Import QaI.
Import Qai.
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
Import QG QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT Qd9.
Import lemmas.
Import Qab.
Import Qbh Qau Qa0.
Import alignment.
Import QcJ QbC Qck.
Import Qo4 Qfp Qfx.
Import extra.
Import option.
Import Qat.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc0.
Import QjB.
Import QIF QIG.
Import QKQ QN1.
Import Qat.
Import Qai.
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
Import QG QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT Qd9.
Import lemmas.
Import Qab Qbh Qau Qa0 QbC QcJ QjB.
Import alignment.
Import QIF.
Import Qc0 QIG Qat QbC Qck QKQ QN1.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
  Definition Yeco {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=exists hp items,Yn s hp/\List.Forall2(YaU s bs)(block_rows++[YaJ])items/\ Yd1 s hp(Ybz bs pl rows n log bo arr region hp)items/\List.NoDup(map Yq items) /\ forall b len,Ybz bs pl rows n log bo arr region hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem Yecp {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->Yeco s bs pl rows n bo arr log region ->exists hp stop old fresh,Yn s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ List.Forall2(YaU t bs)(block_rows++[YaJ])old/\List.Forall2(YaU t hp)tx_rows fresh/\ List.NoDup(map Yq(old++fresh)) /\Yd1 t stop(YdC(Ybz bs pl rows n log bo arr region hp)hp)(old++fresh) /\ w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall b len,YdC(Ybz bs pl rows n log bo arr region hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&old&H&Bind&Group&Unique&Bounds).
destruct(Ytq start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPm start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YclN t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(YcxZ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(YcxP s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(YcxT s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem Yecq {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc0.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc0.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Yeco s bs pl rows n bo arr log region ->exists tx,Ya2 t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(Yecp start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)as(tx&hp&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
  End Qb11.
Module Qb12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QbX Qab QiG Qat QaN QHG.
Import extra.
Import Qw9 QD1.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Prefix.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Ylp bo arr pl rows n bs cells s).
End Prefix.
End Qb12.
Module Qku.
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
Import QJ QY QaN.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qku.
Module Qb13.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QbX Qab Qol QiG Qat QaN Qa4 QHG.
Import extra.
Import Qaj QbD Qw9 QD1 Qbs QaI.
Import Qc4 ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import QgU Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb QnP Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC Qb10.
Import Qb11.
Import Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import QaYo.
Import Qb12 QD1 Qbf Qdu QDq.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yecr:=map strlit["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition Yecs f:=existsb(fun k=>bool_decide(f=k))Yecr.
Example prefix_readers_checked:forallb(arithmetic_reader 8)Yecr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yect {F}:@read_env F Yecs.
Proof.
intros f R;apply(Yb2 8);unfold Yecs in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition Yecu f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition Yecv(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only Yecs p||Yecv p.
Definition prefix_callee f:=Yecs f||Yecu f.
Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=if mark p then[]else match p with|Seq a b=>inl a::spine_pieces mark b|Dec _ _ _ b=>spine_pieces mark b|DecCall _ _ _ _ q=>inr p::spine_pieces mark q|_=>[]end.
Definition Yecw leaf callee(x:prog 64+prog 64):=match x with|inl a=>Ye9 leaf callee a|inr(DecCall _ _ f _ _)=>callee f|inr _=>true end.
Definition Yecx leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a|inr q=>[q]end.
Definition Yecy leaf mark p:=flat_map(Yecx leaf)(spine_pieces mark p).
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem Yecz p:forallb(Yecw leaf callee)(spine_pieces mark p)=true -> (forall q,List.In q(Yecy leaf mark p) ->leaf q=true ->Yea root start P q) -> (forall q f args,List.In q(Yecy leaf mark p) ->callee f=true ->YN q f args ->YcQ root start P q f args) ->spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold Yecy in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map Yecw Yecx]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A&B);split.
+apply(YbPs root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A&B);split.
+apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.
Section Ordinary.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Ylp bo arr pl rows n bs cells s).
Definition Yed0(s:state 64 F):=inv s/\mapped s/\be s=be start.
  Definition Yed1(s:state 64 F):=exists t,Yx t=Yx s/\Yed0 t.
Local Abbreviation sites:=(Yecy prefix_leaf YnH(Ydm false)).
  End Ordinary.
End Qb13.
Module Qb14.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ QbX Qcb QoJ QZ Qae Qad Qav Qab Qol QiG Qat QaN Qa4 QHG.
Import extra.
Import QaU Qw9 QD1 Qbs QaI.
Import Qag Qc4 QaS ProtectedGlobal.
Import QaX QaT.
Import lemmas.
Import QgU QcD Qau Qfq Qa7 QbJ Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import Qzo QTO Qgq.
Import ffi.
Import QaRP.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC Qb10.
Import Qb11 Qdu Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import Qzo QGy Qdd Qbq QaS.
Import Qb13 QD1 QaY7 Qage Qav QcD QoJ Qcb Qag ProtectedGlobal.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma Yed2 {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbR s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->YJ1 s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(YcxG _ _ _ _ J).
Qed.
Lemma Yed3 {F}(s:state 64 F)bo arr idx:YJ1 s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
  Definition Yed4 f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "htab_new").
Definition Yed5:=map strlit["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition Yed6 f:=existsb(fun k=>bool_decide(f=k))(Yed5++[strlit "trap_with"]).
Example checked_factory_family:forallb(YaG(YdTW(strlit "EvmErr"))Yed6)(functions guestAst)=true/\ forallb Yed6 Yed5=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yed7(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k Yed4)(functions guestAst) &&keeps_key k Yed4 b)Yha.
Example keys_alloc:Yed7(Yh guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_htab:Yed7(Yh guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_te:Yed7(Yh guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:Yed7(Yh guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
  Definition Yed8:=fold_left YqS(map strlit["memzero";"te_new";"msg_new"])Ycsw.
Lemma Yed9 {F} low:@Yta(YaK low)F Yed8.
Proof. exact(Ypf YqS(@Yta(YaK low)F)(@YDk _(Ytj low)F)_ Ycsw(Ycsx low)). Qed.
Definition YedA(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition YedB(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma YedC {F}(env:bool)(s t:state 64 F)ret:code s=Yi ->evaluate(YedB env,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\(w2n m<=w2n Yy ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[YedB]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(Ybvs s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YedD {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f Yed5 ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeL _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdTY _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Section Factories.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>Ylp bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(Yed1 start bo arr pl rows n bs cells).
Definition YedE f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
  Local Abbreviation sites:=(Yecy prefix_leaf YnH(Ydm false)).
  End Factories.
End Qb14.
Module QOq.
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
Import QN QT QJ QQ Qad Qae QaT QaK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qaa QZ Qar QaZK QaZJ Qc4 QoJ QgY.
  Theorem YedF {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YJ1 s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->let slot:=(arr+idx*n2w 16)%w in exists next,globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ w2n hp+8<=w2n next<=w2n Yy/\ memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M Hp(oldhp&buf&bs&tab&H&Sk&Lo&Sp& (Bo&BoEnd& (old&Ptr&Fit&Hi) &Flds) &Rows)Ix Run slot.
unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
rewrite Hp in Ptr;injection Ptr as<-.
destruct(Flds 56 arr(or_introl eq_refl))as(_&A).
destruct(Flds 64 idx(or_intror(or_introl eq_refl)))as(_&K).
destruct(Ycx7 s t rv Run)as(len&Len).
destruct(Ycww s t hp len rv M Hp Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yao s bo off w ->Yao pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yo;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(Ycx0 pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.
Import QcD QaZM.
Lemma YedG {F}(s t:state 64 F)bo arr idx rv:mapped s ->YFl s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YFl t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap& (B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(Ycx7 s t rv Run)as(len&Len).
destruct(Ycx2 s t hp bo arr idx bs tab(journal_output_regions key log bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) (or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Rows Run)as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first[split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
Import QaP.
Lemma YedH {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YJ1 s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->forall b len,w2n b+len<=w2n hp ->YU b len bo 72 ->YU b len arr 128 ->forall a,YA b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(YedF s t hp bo arr idx rv M H Output Ix Run)as(next&G&Span&Count&Keep).
destruct Output as(h&buf&bs&tab&Old&Sk&Lo&Gap& (B&BoEnd&top&Fields) &Rows).
destruct top as(q&Q&Fit&Hi).
unfold Yn in H,Old;rewrite H in Old,Q;injection Q as<-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold YU in Out,Arr;unfold YA in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.
Import Qau QbM QdC.
Lemma YedI {F}(s t:state 64 F)hp bo arr idx rv owns items:mapped s ->Yn s hp ->YJ1 s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Yd1 s hp owns items ->owns bo 72 ->owns arr 128 ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\Yd1 t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(YedF s t hp bo arr idx rv M H Out Ix Run)as(next&G&Span&Count&Frame).
exists next;split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YxZ s t hp next owns items Group ltac:(lia)D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready&Apart).
destruct(Ydn s hp q b len Ready Seg)as(_&End).
apply(YedH s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold YU in*;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold YU in*;tauto.
Qed.
End QOq.
Module QTj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhQ Qog QoQ QbC Qdr Qbh Qcy Qcv Qaa Qau QbM Qa7 QaP Qab Qae Qbk QaT Qar QZ.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QOq QgY QcD QQ QT QZ Qaa.
Local Lemma YedJ {F}(s t:state 64 F)bs(hp:word64)items:w2n bs+80<=w2n hp ->memaddrs t=memaddrs s -> (forall a,YA bs 80 a ->memory t a=memory s a) ->List.Forall2(YaU s bs)(block_rows++[YaJ])items ->List.Forall2(YaU t bs)(block_rows++[YaJ])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[YaJ])in*.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows YaJ List.app List.In]in H.
repeat destruct H as[<-|H];try(vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((Dom&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold Yj in*;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.
Theorem YedK {F}(s t:state 64 F)bs pl rows n bo arr idx rv:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YFl s bo arr idx ->w2n idx<8 ->YIr s bs pl rows n bo arr ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YIr t bs pl rows n bo arr/\ forall hp top segments records zones,Yn s hp ->Yn t top ->Y4U s hp bs segments records zones ->Y4U t top bs segments records zones.
Proof.
intros M Bs J Ix(hp&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Run.
pose proof(YcxG _ _ _ _ J)as Out.
destruct(J)as(old&key&l&bs0&tab&Old&Sk&L&Cap&Low&Before&End&Gap&Fields&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Read as(Bs0&Tab&Sp&Head&TabEnd&Away&Contents);rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YedH s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(YedF s t hp bo arr idx rv M H Out Ix Run)as(top&Gl&Grow&Count&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(BoR:YEf bs pl rows n log bo arr buf bo 72)by(unfold YEf,Ybz,journal_output_regions,YLV;auto 12).
assert(ArrR:YEf bs pl rows n log bo arr buf arr 128)by(unfold YEf,Ybz,journal_output_regions,YLV;auto 12).
destruct(YedI s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)as(next&Next&Span&NewGroup).
unfold Yn in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as<-.
assert(Header:forall a,YA bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YU in*;tauto.
- specialize(Away arr 128(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold YU in*;tauto. }
assert(ReadyTop:YaC t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp top _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl D B _).
intros b len a Seg Cell.
destruct(Ydn s hp r b len(conj Base(conj W(conj Wide Content)))Seg)as(Begin&Bound).
apply(Keep b len Bound);[unfold YU;right;lia|unfold YU;right;lia|exact Cell].
}
assert(Binding:List.Forall2(YaU t bs)(block_rows++[YaJ])items)by(exact(YedJ s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
*exact ReadyTop.
*split;[|exact Scratch].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
-- exact(Apart b len c k(or_introl Prefix)Segment).
-- right;pose proof(Ydn s hp r c k Ready Segment)as(_&Bound);lia.
-- exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros h z segments records zones Old Top(Peers&IndexView).
unfold Yn in Old,Top;rewrite H in Old;injection Old as<-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as<-.
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yvp t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q.
assert(q=r).
{ apply(Ya8 t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QTj.
Module Q00.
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
Import Qam Qdb Qbb Qagc QaP Qgv.
Open Scope N_scope.
Lemma YedL {F}(s t:state 64 F)bo off name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->evaluate(accumulate off name,s)=(r,t) ->globals t=globals s/\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[Ybb(strlit "bo")off;Var Local name]:exp 64)in*.
pose proof(YdJ s(strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;auto].
destruct(Yx1 s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _<-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Q00.
Module Qb15.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaz QQ QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz Qsq QPy QoJ QEm Qev Qar Qma.
Lemma YedM {F}(s t:state 64 F)off v bo arr idx: (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->YJ1 s bo arr idx ->YJ1 t bo arr idx.
Proof.
intros Before O Run(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
pose proof Rows as(B&Slot&Floor&TabGap&Fit&Sep&Shape).
pose proof(Sep bo 72(or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold YU in Apart.
pose proof(YcuM s t bs off tab v B O ltac:(lia)Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp,buf,bs,tab;split;[unfold Yn;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (old&Pr&Span&Hi) &V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply Yo;pose proof(w2n_lt old);lia).
unfold Yj;rewrite(proj2(YcuM s t bs off _ v B O ltac:(rewrite Addr;lia)Run));exact W.
- apply(YcuE s t hp bs tab _ Rows ltac:(now rewrite G)Dom Byte).
intros a Room _;exact(proj2(YcuM s t bs off a v B O Room Run)).
Qed.
Lemma YedN {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(Yrv,s)=(None,t) ->YJ1 s bo arr idx ->YJ1 t bo arr idx.
Proof.
intros Before M Run S;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ye5m z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(YedM en z(n2w 1)val bo arr idx);[exact Before|unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(Ye5m s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qb15.
Module QwK.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb2 QeS QdT QeO Qab Qdz Qma Qb15 QoJ Qev Qcb QcD QZ.
Lemma YO7 {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbR s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->YJ1 s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(YcxG _ _ _ _ J).
Qed.
Lemma YedO {F}(s:state 64 F)bo arr idx:YJ1 s bo arr idx ->Yj s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
End QwK.
Module Q1K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhQ Qog QoQ Qdr Qbh Qcy Qcv QbW Qau QbM QdC Qa7 QaP Qab Qae Qbk QaT Qar.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import QTj Qbb.
Theorem YedP {F}(s t:state 64 F)bs pl rows n bo arr hp top:Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YA bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yd1 s hp(YEf bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaC s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq q)) ->YaC s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YIr s bs pl rows n bo arr ->YIr t bs pl rows n bo arr/\forall parts records zones,Y4U s hp bs parts records zones ->Y4U t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix(h&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Next:Yd1 t top(YEf bs pl rows n log bo arr buf)items).
{ apply(YxZ s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy&Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:YaC t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp top _ _ _(table_lanes r)_ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index(conj Base(conj W(conj Wide Content)))b len Seg a Cell). }
assert(Binding:List.Forall2(YaU t bs)(block_rows++[YaJ])items)by(exact(QTj.YedJ s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
*exact(Apart b len c k(or_introl Prefix)Segment).
*right;pose proof(Ydn s hp r c k Ready Segment)as(_&Bound);lia.
*exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros parts records zones(Peers&IndexView).
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yvp t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q;assert(q=r).
{ apply(Ya8 t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Q1K.
Module Q1L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhQ Qog QoQ QbC Qdr Qcy Qcv QbW Qau QbM Qa7 QaP Qab Qae QaT Qar.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import Qbb.
Import Q1K.
Theorem YedQ {F}(s t:state 64 F)bs pl rows n bo arr hp top low:Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->YIr s bs pl rows n bo arr ->YIr t bs pl rows n bo arr/\forall parts records zones,Y4U s hp bs parts records zones ->Y4U t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(YedP s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a[L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:YEf bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))by(unfold YEf,Ybz;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_&Sep).
pose proof(Ydn s hp q b len Rdy Seg)as(Min&Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep(n2w 88)(w2n bs+80-88)b len Front Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&_&Key&_&Order&R&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(q=r)by(apply(Ya8 s hp hp q r(YaQ s hp q Ready) (YaQ s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(Ydn s hp r b len Ready Seg)as(Begin&Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Q1L.
Module Q1R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QbW Qks Qeh Qeo Qog QqC QJ Qae Qaa Qab QQ QT Qad Qmc.
Open Scope N_scope.
Import Qar QZ Qcb.
Import QiG.
Import Qmc Q1K QbM Qa7 Qau QoQ QaT Qbh Qbk QeJ QbW.
Lemma YedR {F}(s t:state 64 F)hp top bs tab owns:YyY s hp bs tab owns ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w -> (forall a,YaC s hp(Yng tab a) ->forall b len,YV(Yng tab a)b len ->forall x,YA b len x ->memory t x=memory s x) ->YyY t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(YclF s hp bs tab owns R)as(a&Ready&Apart).
destruct Ready as(Base&Width&Wide&Content).
assert(New:YaC t top(Yng tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf3 s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content)))b len Seg x In). }
destruct R as(Bs& (D&W) &Floor&Gap&Fit&Sep&_).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(YclG t top tab a owns New Apart).
Qed.
Theorem YedS {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) -> (forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,YA bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yd1 s hp(YEf bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaC s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq q)) ->YaC s hp q ->forall b len,YV q b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall tab,Yj s bs 72=Word tab ->forall a,YaC s hp(Yng tab a) ->forall b len,YV(Yng tab a)b len ->forall x,YA b len x ->memory t x=memory s x) -> (forall dir parts records zones floor,YcV s hp dir parts records zones ->Y4U s hp bs parts records zones ->YwS dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcI parts records zones cell 8 ->forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys(Payload& (idx&Journal) &Index&h&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
pose proof(proj1 Dir)as Old;unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yha;cbn[List.In];tauto.
destruct(YedP s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yj;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yj;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(YedR s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yp0 s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yha;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q1R.
Module QA1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QbW Qeh Qeo Qog QqC QJ Qae Qaa Qab QQ QT Qad.
Open Scope N_scope.
Import Qar QZ Qcb.
Import QiG.
Import QbM Qa7 Qau QoQ QaT Qbh Qbk QeJ QbW Q1R Qeo.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell:word 64 ->Prop:= |read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell(pl+n2w off)%w|read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell(bo+n2w off)%w|read_block a:YA bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a|read_table tab b len a:YaC s hp tab ->YV tab b len ->YA b len a -> ((exists log buf items,Yd1 s hp(YEf bs pl rows n log bo arr buf)items/\ List.Forall2(YaU s bs)(block_rows++[YaJ])items/\List.In tab items) \/FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq tab)) \/exists dir arrays,Yj s bs 72=Word dir/\tab=Yng dir arrays) ->catalog_read_word s hp bs pl rows n bo arr cell a|read_directory dir parts records zones floor b len a:YcV s hp dir parts records zones ->Y4U s hp bs parts records zones ->YwS dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcI parts records zones cell 8 ->YeE s hp dir parts records zones b len ->YA b len a ->catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem YedT {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(YedS s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma YedU {F}(s:state 64 F)hp bs pl rows n bo arr cell:Yn s hp ->YbR s bo arr pl rows n bs cell ->forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp((Bs&PlLo&PlEnd&_) & (idx&h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read) &_).
unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
destruct Out as(_&_& (q&Ptr&Fit&_) &_);unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold YA in C;lia.
- destruct(Ydn s hp r b len Ready S);unfold YA in C;lia.
- pose proof(YnP s hp dir parts records zones Cat b len Piece);unfold YA in C;lia.
Qed.
End QA1.
Module Qb16.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QQ Qak QbX Qcb QZ Qae Qad Qab Qol QiG Qat QaN Qa4 QHG Qbp.
Import extra.
Import Qaj Qw9 QD1 Qbs QaI.
Import Qag Qc4 ProtectedGlobal.
Import QgK QaX QaT.
Import lemmas.
Import QgU Qau Qfq Qa7 QbJ Qsa Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP QavT QtL Qazl Qazm.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC Qb10.
Import Qb11.
Import Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import QaYo QaNV Qb13 Qb14 QD1 QA1 QaY7 QatF Qag Qcb Qbp QaN Qb12 Qdu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Frozen.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>Ylp bo arr pl rows n bs cells s).
Definition YedV(t:state 64 F):=mapped t/\be t=be m/\(exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) /\ (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\ (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,Yx x=Yx t/\YedV x.
Lemma frozen_same s t:Yx t=Yx s ->frozen s ->frozen t.
Proof. intros E(x&Ex&Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:Yl t=Yl s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold Yx;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma YEL t:mapped t ->be t=be m ->frozen t ->YedV t.
Proof.
intros Mt Bt(x&E& (Mx&Bx& (top&Top&Span) &Reads&Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma YI9 t:YedV t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.
Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:Yn m h0.
Lemma YedW t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(YEL t Mt Bt Ft)as(_&_& (top&Top&Lo&Hi) &Reads&Keys).
destruct Im as(Out&All);destruct Cells as(c0&C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->YbR t bo arr pl rows n bs c).
{ intros c Hc;apply(YedT m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt); [exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(Yed2 t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold Yj;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(Yed3 m bo arr _ Out).
Qed.
Lemma YedX c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(YedU m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.
  Lemma YedY u t hu:YedV u ->Yn u hu ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) -> (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YedV t.
Proof.
intros(_&_& (top&Top&Lo&_) &Reads&Keys)Hu Mt Bt(top' &Top' &Lo' &Hi')Low K.
unfold Yn in Top,Hu;rewrite Hu in Top;injection Top as<-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(YedX c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
  Lemma YedZ u t:YedV u ->mapped t ->be t=be m ->globals t=globals u -> (forall a,w2n a<w2n h0 ->memory t a=memory u a) ->YedV t.
Proof.
intros(_&_& (top&Top&Span) &Reads&Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(YedX c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.
  Lemma Yeda {F}(u t:state 64 F)f args b ls rt ret hu:YedE f=true ->mapped u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yn u hu ->w2n hu<=w2n Yy -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) /\ (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\ (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold YedE in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs&_&L&_).
assert(Body:exists g,(exists ps sh,FLOOKUP Yi f=Some(ps,(Yh g,sh))) /\Yed7(Yh g)=true/\ (f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=YO0 k) /\ (f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=YedA env/\Yh g=YedB env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g& (ps&sh&Fn) &Kg&Blk&Ctor).
assert(Eb:b=Yh g)by exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 Yha ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold Yed7 in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);apply Bool.andb_true_iff in Kg as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Ycsy k u t args b ls rt ret(w2n hu)(Y8C(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Ycsy k u t args b ls rt ret(w2n hu)(Y8C(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Ctor Fc)as(env& -> &_).
assert(Floor:Yed8(YedA env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(Yed9(w2n hu)(YedA env)Floor vs b ls rt L'(dec_clock u)t ret Mu(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(Ycsy k u t args b ls rt ret(w2n hu)(Y8C(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(Ycsy k u t args b ls rt ret(w2n hu)(Y8C(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Ctor Fc)as(env&_&Eg);rewrite Eb,Eg in Run.
destruct(YedC env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p&P&Keep).
assert(Hs:Yn(set_locals ls(dec_clock u))hu)by exact H.
unfold Yn in P,Hs;rewrite Hs in P;injection P as<-.
intros a Lo;exact(Keep Limit a Lo).
Qed.
Local Abbreviation full:=(Ydm false).
  Local Abbreviation body:=(before_mark YnH(Ydm false)).
Local Abbreviation sites:=(Yecy prefix_leaf YnH body).
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variable target:prog 64.
End CutSpine.
Section Sites.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:Ylp bo arr pl rows n bs cells m.
Hypothesis H0:Yn m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Sites.
  End Qb16.
Module Qb17.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf QcT Qak QbX Qae Qad Qav Qab Qol QiG Qat QaN Qa4 Qax QHG Qbp.
Import extra.
Import QbD Qw9 QD1 Qbs QaI Qaa.
Import QeZ Qc4 Qdl ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import QgU Qau Qfq Qa7 QbJ Qfp Qfx Qbj Qao.
Import Qet.
Import option.
Import QbY QaP QavT QtL Qazl Qazm.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qdx Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import Qzo QTO Qgq.
Import ffi.
Import QaRP.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC QdX Qb10.
Import Qb11.
Import Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import Qb16 Qb13 Qb14 QD1 QA1 SiteTracker QcT Qdl Qc4 QeZ Qav Qbp Qdx Qrd Qad Qax Qbw QGy Qzo QbD Qdu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yedb f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit["te";"m";"al_addrs"].
Definition Yedc(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition Yedd(p:prog 64):=match p with panLang.Store a _=>Yedc a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition Yede(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition Yedf(env:list varname)(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env&& (w2n c<=?4096) |Var Local x=>existsb(fun k=>bool_decide(x=k))env|_=>false end.
Lemma Yedg env(a:exp 64):Yedf env a=true -> (exists x,a=Var Local x/\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env/\w2n w<=4096).
Proof.
unfold Yedf;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H&Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k&In&E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fr env a&&fr(Yede a env)b|If _ a b=>fr env a&&fr env b|While _ b=>fr(Yede b env)b|Dec y _ _ b=>fr(drop y env)b|DecCall y _ f _ b=>fr(if Yedb f then y::drop y env else drop y env)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end|panLang.Store a _=>negb(Yedc a) ||Yedf env a|_=>true end.
Definition Yedh {F} low(env:list varname)(s:state 64 F):=forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n Yy.
Lemma Yedi {F}(s u:state 64 F)low env pr:Yedh low env s -> (forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->Yedh low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I&Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.
  Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=Yi ->Yedb f=true ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->Yn s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs&_&L&_).
assert(Hs:Yn(set_locals ls(dec_clock s))hp)by exact H.
unfold Yedb in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex L')as(nv&_&Ln& ->).
destruct(YdU(set_locals ls(dec_clock s))u nv val C ltac:(unfold Ya;exact Ln)Run)as(p&P&_&_& -> &_).
unfold Yn in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(Yak _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(Yak _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(Ybvs(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.
Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->Yedh low env s ->lchild p s q u ->exists env',fr env' q=true/\Yedh low env' u.
Proof.
intros At A O L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yedi s _ low env _ O);intros k K;apply Yg7;exact(YsR x k K)].
- exists env;split;[tauto|exact O].
- exists(Yede p env);split;[tauto|apply(Yedi s u low env _ O)].
intros k K;exact(YeJ k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yede p env);split;[exact A|apply(Yedi s _ low env _ O);intros k K;reflexivity].
- exists(Yede p env);split;[cbn[fr];unfold Yede;rewrite filter_idem;exact A|].
apply(Yedi s u low env _ O);intros k K.
rewrite(YeJ k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(Yedi s _ low env _ O)].
intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
- exists(if Yedb f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yedh low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yedi s _ low env _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(Yedb f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->Yedh low env e ->lreach b e q u ->exists env',fr env' q=true/\Yedh low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Local Abbreviation sites:=(Yecy prefix_leaf YnH body).
  Fixpoint Yedj(p:prog 64):bool:=Yedd p||match p with|Seq a b|If _ a b=>Yedj a||Yedj b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yedj b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>Yedj b|_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with|Seq a b|If _ a b=>callees a++callees b|While _ b|Dec _ _ _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad||existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l)end.
Definition Yedk:=Eval vm_compute in iter 40(map fst(filter(fun d=>Yedj(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f Yedk).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(YaG Yedd clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(YaG no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yedl(p:prog 64):=match p with DecCall _ _ f _ _=>Yedb f|_=>false end.
Example tracked_observer_checked:forallb(YaG Yedl Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:YDZ body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Yedc a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YBS no_mark clean clean_calls _ _ _ _(YJ _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _ Cm _ _ Rp)as Cs.
pose proof(YeL Yedd clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS Yedd clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk.
cbn[Yedd]in Mk;congruence.
Qed.
Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Yedc a=true ->exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f args tl s Ls Tf.
destruct(YpF Yedl body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u body_fresh_checked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yedg env a Fq)as[(x& -> &In)|(x&w& -> &In&Fc)].
- destruct(Ok _ In)as(p&Lp&Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p&Lp&Lo&Hi).
assert(Off:Yzh x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))by(cbn[Yzh];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(YaeB x _ _ u p Off Lp)|].
rewrite Yo;[lia|change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.
Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:mapped m ->Ylp bo arr pl rows n bs cells m ->Yedc a=true ->Yea body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEL bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
apply YI9;apply(YedZ bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
  End Qb17.
Module Qb18.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QBS.
Definition destination_key:=panLang.Load One(message_slot 32).
Local Opaque destination_key.
End Qb18.
Module Qb19.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ Qrd.
Definition Yedm(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.
Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with|Seq a b=>destination_fields lo hi a&&destination_fields lo hi b|panLang.Skip=>true|Store a e=>match Yzh(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&Yedm e|_=>false end|_=>false end.
End Qb19.
Module Qb1A.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qbb Qbt QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Qaak.
Definition recipient_choice:=match Yd1Z with Seq _(DecCall _ _ _ _(Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qb1A.
Module Qb1B.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qn3 QaD QGj QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QYn QeT Qf7 QaG9.
Definition Yedn:=match find_binding(strlit "h")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yedo:=match Yedn with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Yedp:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition Yedq:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition Yedr:=discard "keccak256"[Yedp;Yedq;loc "h"].
Definition Yeds:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma Yedt:Yedn=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Yedo/\ Yedo=Seq Yedr(Seq Yeds(YbVT(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem Yedu {F}(s t:state 64 F)ret st pad h out mark frame:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->YyR frame st pad h ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yedo,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 Yedt)in Run.
destruct(YaE Yedr _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaE Yeds _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbVT in Done;destruct(YaE(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ybw7 s u _ _ _ C Hash)as(len&Len).
pose proof(Ybmp s u Yedp Yedq(loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yh8 _ _ _ _ Hash)as Lu;pose proof(Yh8 _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVM v z mark Cv Mv Release)as(_&Mem&G).
apply YbVU in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbII u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb1B.
Module Qb1C.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yedv {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->YbDe s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_&&_)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
apply(YbDn entry z dst len ret C);try assumption;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qb1C.
Module Qb1D.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY Qb1B QaCu.
Definition Yedw:=match find_binding(strlit "hl")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Yedx:=discard "rlp_encode_list_header"[Yedp;loc "payload"].
Example contract_header_shape:Yedw=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq Yedx Yedn).
Proof. reflexivity. Qed.
Lemma Yedy {F}(s t:state 64 F)buf width:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(Yedx,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s Yedp=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold Yedp;cbn[eval extra.OPT_MMAP];rewrite(Ybh _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[Yedp;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yo;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybfu st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&_&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qb1D.
Module Qb1E.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT Qf7 Qb1B Qcm.
Theorem Yedz {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yedn,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Yedt)in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yex in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdU st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yac h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Yedu b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaT|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yac h(n2w 32)));lia.
- unfold YyR,Yiy,Yn5;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End Qb1E.
Module Qb1F.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QeT QoK QmY Qb1D Qb1E Qcm.
Theorem Yee0 {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yedw,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbDu YbDv YbDw(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEj entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaE Yedx _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(Yedy b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaT)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yh8 _ _ _ _ Store)as Loc.
apply(Yedz u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yn;rewrite Gu;exact Hp.
- exact Fit.
- unfold Yb5;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(YbBn frame buf(memory b) (memory u)Keep Low).
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qb1F.
Module Qb1G.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX QaO Qa3 Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT Qb1D Qcm Qgv Qb1F QYJ QYI.
Definition Yee1:=YOT(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition Yee2:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)])Yedw.
Definition Yee3:=Seq Yee1(Seq cursor_advance Yee2).
Definition Yee4:=match find_binding(strlit "w")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:Yee4=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance Yee3).
Proof. reflexivity. Qed.
Theorem Yee5 {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yee3,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaE Yee1 _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaE cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(Y05(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq Yee1 cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEJ s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yx1 _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(Yee0 b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yn u h);unfold Yn;rewrite G;exact Hp.
- change(Yb5 u st pad frontier);unfold Yb5;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "buf") (Y05(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaT.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "out") (Y05(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "mark") (Y05(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(YbBn frame buf(memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb1G.
Module Qb1H.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qax Qa6 Qad Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT Qcm QYJ QYI Qb1G QP1.
Theorem Yee6 {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yee4,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yo;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaE cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbEd s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yo;lia).
apply(Yee5 u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yn;rewrite Glob;exact Hp.
- unfold Yb5;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybf(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybf(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybf(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(YbBn frame buf(memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qb1H.
Module Qb1I.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qd6 QfB Qa1 QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT Qcm Qb1H.
Theorem Yee7 {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->Yiy(cells frame)(Yn5(w2n out)20) ->holds frame(memory s) ->evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe L0)as ->.
destruct(Ymd(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdU a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yn s base)in At;unfold Yn in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yac hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaT.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybh _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(Yee6 u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yn;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yat;[discriminate|exact Buf].
- apply YaT.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qb1I.
Module Q7X.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf QcT Qak QbX Qcb Qae Qad Qav Qab Qol QiG Qat QaN Qa4 QHG Qbp.
Import extra.
Import QaU QbD Qw9 QD1 Qbs QaI.
Import Qag Qc4 Qdl ProtectedGlobal.
Import QaY QaX Qaq QaT.
Import lemmas.
Import Qan QgU Qau Qfq Qa7 QbJ Qfp Qfx Qbj Qao.
Import Qet.
Import option.
Import QbY QaP QavT QtL Qazl Qazm.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qch QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC QdX Qb10.
Import Qb11.
Import Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import Qb16 Qb17 Qb13 Qb14 QD1 QA1 SiteTracker QcT Qdl Qc4 Qav Qbp Qad QbD Qdu Qag Qage QatF QaP QeT Qf7 QCG Qcm Qb1I QqB Qbb Qan QaY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yee8(e:exp 64):option varname:=match e with|Var Local x=>Some x|Op asm.Add(Var Local x::_)=>Some x|_=>None end.
Definition Y9z(f:funname)(args:list(exp 64)):option varname:=if bool_decide(f=strlit "memcpy")then match args with d::_=>Yee8 d|_=>None end else if bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")then match args with[_;_;d]=>Yee8 d|_=>None end else None.
Definition call_names:=map strlit["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match Y9z f args with|Some x=>negb(memb x call_names) ||memb x env|None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fw env a&&fw(Yede a env)b|If _ a b=>fw env a&&fw env b|While _ b=>fw(Yede b env)b|Dec y _ _ b=>fw(drop y env)b|DecCall y _ f args b=>dest_ok env f args&&fw(if Yedb f then y::drop y env else drop y env)b|panLang.Call o f args=>dest_ok env f args&&match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end|_=>true end.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with|panLang.Call _ f args|DecCall _ _ f args _=>match Y9z f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p||match p with|Seq a b|If _ a b=>has_call_mark a||has_call_mark b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_call_mark b|_=>false end.
Definition Yee9:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition Y6Z f:=negb(memb f Yee9).
Example call_clean_marks:forallb(YaG call_mark Y6Z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(YaG no_mark Y6Z)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Y6Z body=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeeA:=map strlit["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l))end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::YeeA).
Definition YeeB f:=memb f writer_family.
Example writer_family_closed:forallb(YaG(YdTW(strlit "EvmErr"))YeeB)(functions guestAst)=true/\ forallb YeeB YeeA=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YeeC(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k allow)(functions guestAst) &&keeps_key k allow b)keys.
Definition YeeD:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"memcpy";"keccak256"]).
Definition YeeE f:=memb f YeeD.
Example memcpy_keys:YeeC YeeE(strlit "heap_ptr"::Yha)(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:YeeC YeeE(strlit "heap_ptr"::Yha)(Yh guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:YeeC YeeB Yha(Yh guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeeF f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qag.entry_ok k YeeF)(functions guestAst) &&keeps_key k YeeF body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YeeG {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f YeeA ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeL _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdTY _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Lemma YeeH {F}(u z:state 64 F)args b ls rt r low:code u=Yi ->QJ.entry_call u(strlit "memcpy")args b ls rt -> (forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->low<=w2n dv/\w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo&Room&Fit).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YXV en z dv(w2n nv)r ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.
Lemma YeeI {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "keccak256")args b ls rt ->FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 -> (forall a,R a ->w2n st+200<=w2n a/\w2n pad+136<=w2n a) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+32<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Y8C R(memory u)).
assert(Perm:YyR frame st pad ov).
{ unfold YyR,Yn5;cbn[cells frame Y8C].
split;[|split];intros a Ra(Hi&Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(Ybmo en z st pad ov(w2n nv)r Cu Kst Kpd ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity) (w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.
Lemma YeeJ {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->Yb5 u st pad YG ->Yn u hp ->w2n hp<=w2n Yy -> (forall a,R a ->w2n YG<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+20<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\Yn z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)], (Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro&Out).
set(frame:=Y8C R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yee7 en z hp ov st pad YG r frame Cu Hp Fit Layout ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low ltac:(intros a Ra(Hi&Lo);pose proof(Out a Ra);unfold Yn5 in*;lia)(fun a _=>eq_refl)Run)as(Kept&Hz)end.
exact(conj Kept Hz).
Qed.
  Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma YeeK env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->Yedh low env s ->lchild p s q u ->exists env',fw env' q=true/\Yedh low env' u.
Proof.
intros At A O L;pose proof(Yda b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yedi s _ low env _ O);intros k K;apply Yg7;exact(YsR x k K)].
- exists env;split;[tauto|exact O].
- exists(Yede p env);split;[tauto|apply(Yedi s u low env _ O)].
intros k K;exact(YeJ k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yede p env);split;[exact A|apply(Yedi s _ low env _ O);intros k K;reflexivity].
- exists(Yede p env);split;[cbn[fw];unfold Yede;rewrite filter_idem;exact A|].
apply(Yedi s u low env _ O);intros k K.
rewrite(YeJ k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(drop key env);split;[exact A|apply(Yedi s _ low env _ O)].
intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity.
- destruct A as(_&A);exists(if Yedb f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yedh low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yedi s _ low env _ O);intros k K;rewrite Yg7 by exact(YsR key k K);reflexivity. }
destruct(Yedb f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem YeeL env q(u:state 64 F):fw env b=true ->Yedh low env e ->lreach b e q u ->exists env',fw env' q=true/\Yedh low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(YeeK env' p s q u R A' O' L).
Qed.
End WriterTracker.
Local Abbreviation sites:=(Yecy prefix_leaf YnH body).
Definition YeeM(args:list(exp 64)):=match args with d::_=>match Yee8 d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with[_;_;Var Local x]=>memb x call_names|_=>false end.
Definition YeeN(q:prog 64):=match q with|panLang.Call _ f args|DecCall _ _ f args _=> (negb(bool_decide(f=strlit "memcpy")) ||YeeM args) && (negb(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")) ||out_shape args) |_=>true end.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y6Z p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YBS no_mark Y6Z call_clean_calls _ _ _ _(YJ _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Y6Z f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _ Cm _ _ Rp)as Cs.
pose proof(YeL call_mark Y6Z call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS call_mark Y6Z call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma writer_dest_fresh q f args u x:reached body m q u ->YN q f args ->Y9z f args=Some x ->memb x call_names=true ->exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yy.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(YpF Yedl body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YeeL body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:Ylp bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma YeeO u t:YedV bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) ->(forall a,R a ->memory t a=memory u a) -> (forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->YedV bo arr pl rows n bs cells m h0 t.
Proof.
intros(_&_&_&Reads&Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
Lemma YeeP(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=Yi ->YeeC allow keys(Yh g)=true ->evaluate(Yh g,set_locals ls(dec_clock u))=(r,t) ->forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold YeeC in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Hypothesis Im:Ylp bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:Yb5 m st pad YG.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c&Hc&Rd);exact(YedX bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YG<=w2n a.
Proof. intros(c&Hc&Rd);exact(Sponge c a Hc Rd). Qed.
  Lemma reached_sponge q u:reached body m q u ->Yb5 u st pad YG.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yaj _ _ Cs body m q u(proj1 Mm)Bs At)as(_&Gs).
destruct(Yaj _ _ Cp body m q u(proj1 Mm)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,args=d::rest ->Yee8 d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Lemma YeeQ q f args:YeeN q=true ->YN q f args -> (f=strlit "memcpy" ->YeeM args=true) /\ (f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YeeN]in A;apply Bool.andb_true_iff in A as(A1&A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.
Lemma frozen_memcpy_site q args:YeeN q=true ->YN q(strlit "memcpy")args ->memcpy_index_ok q args ->YcQ body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEL bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YeeG u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(YeeQ q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold YeeM in Sh;destruct(Yee8 d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:Y9z(strlit "memcpy")(d::rest)=Some x)by(unfold Y9z;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(YeeH u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YeeP YeeE _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YI9;apply(YeeO m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
Lemma YeeR(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as<-;cbn in N2;injection N2 as ->;reflexivity.
Qed.
Lemma frozen_keccak_site q args:YeeN q=true ->YN q(strlit "keccak256")args ->YcQ body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEL bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YeeG u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(YeeQ q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y9z(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(reached_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(YeeI u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YG)with 2701132496 in Ab;lia)ltac:(intros vs o Av N2;rewrite(YeeR u x a1 a2 p vs o Lx Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YeeP YeeE _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YI9;apply(YeeO m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
End FrozenWriters.
  End Q7X.
Module Qb1J.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QaN Qdu Qhi Qagc Qol Qbp Qa4 QgU QbJ.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Definition YeeS(high:bool)(q:prog 64):=match high,q with|false,Store _(RField 0(Var Local k)) |true,Store _(RField 1(Var Local k))=>bool_decide(k=strlit "enc") |_,_=>false end.
End Qb1J.
Module QGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qab QT.
Open Scope N_scope.
Import Qar.
Import QiG.
Import Qa7 Qau QoQ QaT Qbh Qbk Q1R.
Definition YeeT {F}(s:state 64 F)hp bs pl rows n bo arr dst:=forall log buf items,Yd1 s hp(YEf bs pl rows n log bo arr buf)items ->List.Forall2(YaU s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->forall b len,YV q b len ->~YA b len dst.
End QGB.
Module Qb1K.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QaJ QbX Qab Qol QiG Qat QaN Qa4 QHG Qbp.
Import extra.
Import Qw9 QD1 Qbs QaI.
Import Qc4 ProtectedGlobal.
Import QgK QaX QaT.
Import lemmas.
Import QgU Qau Qfq Qa7 QbJ Qsa Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP QavT QtL Qazl Qazm.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5G.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC Qb10.
Import Qb11.
Import Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import QaYo QaNV Qb16 Qb17 Q7X Qb13 Qb14 QD1 QA1 QkW Qbp QaN Qdu QaJ Qw9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeeU(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition YeeV p:=YnH p||YeeU p.
Local Abbreviation full:=(Ydm false).
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Local Abbreviation body_aa:=(before_mark YeeV(Ydm false)).
Local Abbreviation sites_aa:=(Yecy prefix_leaf YeeV body_aa).
Example body_aa_cut:body_aa=before_mark YeeV body.
Proof. vm_compute;reflexivity. Qed.
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem YeeW u p s:caller_path mark target u p s ->reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A&B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.
    Lemma YeeX {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u/\YeDd YeeV src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark YeeV body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site&Path&Rel);destruct(YeDe _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma YeeY {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(YeeX m _ u R)as(src&Path& [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(YeeV _);try discriminate E;injection E as -> ->;exact Path.
Qed.
Lemma YeeZ {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBs _ _ _ _ Step);lia]. Qed.
    End Qb1K.
Module Qb1L.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QaJ QbX Qae Qab Qol QiG Qat QaN QHG Qbp.
Import extra.
Import Qw9 QD1 Qbs QaI.
Import Qc4 ProtectedGlobal.
Import QgK QaX Qca QaT.
Import lemmas.
Import QgU Qau Qfq Qa7 QbJ Qsa Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QKQ QN1.
Import Qb0z.
Import Qdr QqC Qb10.
Import Qb11 Qdu Qsu QO2 QPC Qof QBm Qcw QEN Qr6 Qj5 QUU.
Import Qa5 FrameIterationWork.
Import QaYo QaNV Qb1K Qb16 Qb17 Q7X Qb13 Qb14 QD1 QA1 Qbp QaN Qca Qa7 QaJ QiY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma Yeea {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(Ydm false).
Definition Yuk:=Eval vm_compute in match first_mark YeeV(Ydm false)with Some p=>p|None=>panLang.Skip end.
Definition YMb:=match Yuk with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Example aa_node_shape:Yuk=DecCall(strlit "aa")One(strlit "htab_new")(YHL 20 32)YMb.
Proof. vm_compute;reflexivity. Qed.
Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis Im:Ylp bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Constructor.
  Lemma Y55 {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBs _ _ _ _ Step);lia]. Qed.
Local Abbreviation body_aa:=(before_mark YeeV(Ydm false)).
Local Abbreviation sites_aa:=(Yecy prefix_leaf YeeV body_aa).
  End Qb1L.
Module Qb1M.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaV QaN Qa4 QaX QaO Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE Qbp QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QhI Qac QaP QaY QaZ QhT Qaa QU QbB.
Import asm.
Import QaGF QaB QYC Q4J.
Import Q8g Q9U SiteTracker QdM Qws QeN QqW QaV QI1 Q7X Qb17 Qb1J QaO Qbc.
Lemma Yeeb {F}(initial s t:state 64 F)keys:Ybwf initial keys s ->evaluate(YbwW,s)=(None,t) ->Ybwf initial keys t.
Proof.
intros(M&Keys& (k&K&R) &W)Run.
destruct(Ybwc s t keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")YbwW eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Yeec {F}(initial s t:state 64 F)keys:Ybwf initial keys s ->evaluate(YZE,s)=(None,t) ->Ybwf initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ybvu(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybwe YbwW)(Ybwa(strlit "i"))))),u)=(None,v))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(YdV _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(YdV _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya1 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Ybwf initial keys st)by(apply(Ybwg initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybwh initial _ d keys E Loop)as Mid.
destruct(YcZ _ _ _ _ Next)as(w&V& ->).
apply(Ybwg initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb0b by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
Definition copy_site(high:bool):prog 64:=if high then copy_call YbwY(snd YbwZ)(panLang.Const(n2w 32))else copy_call YbwX(fst YbwZ)(panLang.Const(n2w 20)).
Definition Yeed(p:prog 64):=match p with|panLang.Call _ f(a::_)=>bool_decide(f=strlit "memcpy") &&match Yee8 a with|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma Yeee {F} p(s u:state 64 F)high:lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites Yeed p).
Proof. intro P;apply(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma Yeef {F}(initial s u:state 64 F)keys high:Ybwf initial keys s ->lreach(While Ybwe YbwW)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybwf initial keys x ->eval x Ybwe=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(YbwW,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->Ybwf initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yeeb initial(dec_clock x)y keys A E)|exfalso;exact(YfQ YbwW eq_refl _ _ _ E)]. }
destruct(YdNT _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w& (Mx&Ks& (k&K&Room) &_) &_&_&Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad&_)|[Left|(mid&Put&Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(z&v&Edge&_)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad&_)|[Second|(z&E&Rest)]];[destruct high;discriminate Bad| |].
+destruct(lreach_first _ _ _ _ Second)as[(_& ->)|(z&v&Edge&_)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(Yh8 _ _ _ _ Put)).
exists k;unfold Ya;rewrite Loc;auto.
+pose proof(Yeee _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Lemma Yeeg {F}(initial s u:state 64 F)keys high:Ybwf initial keys s ->lreach(While Ybwd YZE)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybwf initial keys x ->eval x Ybwd=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(YZE,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->Ybwf initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yeec initial(dec_clock x)y keys A E)|exfalso;exact(YfQ YZE eq_refl _ _ _ E)]. }
destruct(YdNT _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w&Ax&_&_&Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2")One Ybvu(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybwe YbwW)(Ybwa(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(acc&_&D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad&_)|(ns&_&D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad&_)|(j&_&D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad&_)|[Loop|(z&_&Inc)]];[destruct high;discriminate Bad| |].
- eapply(Yeef initial _ u keys high);[|exact Loop].
apply(Ybwg initial x _ keys Ax(proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(Yeee _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Import Qol Qa4 Qb1K Qb13 QD1 QiG Qdl Qae QsB Qnv Qb1L.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Definition cut_key_tail:=before_mark YnH Ybwj.
Definition cut_key_fields:=before_mark YnH YQg.
Example copy_binding:exists args,binding_before_sites(Yvo(strlit "al_keys"))Yeed body=Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Ybwd YZE)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites Yeed cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yy ->lreach cut_key_tail en(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(k&V&Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(mid&SetI&After)]];[destruct high;discriminate Bad| |].
{ pose proof(Yeee _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcZ _ _ _ _ SetI)as(iv&_& ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad&_)|[Loop|(z&_&Tail)]];[destruct high;discriminate Bad| |].
- eapply(Yeeg en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact A]]|split]].
+exists 0;split;[apply Yat;[discriminate|apply YaT]|unfold Ybwb;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia].
+reflexivity.
- pose proof(Yeee _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->reached body m(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args&B).
destruct(YeXs _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid&Before&Rest).
pose proof(Yaa _ _ _ _(YBN _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(YpF Yedl body m mid _(w2n h0)tracked_observer_checked(proj1 M)body_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys&Ptr&_&Fit).
destruct(Yl2 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YI _ _ _ _ Run Mm)|apply YaT|exact Fit|exact Tail].
Qed.
Definition Yeeh(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark YeeV(Ydm false)).
Local Abbreviation sites_aa:=(Yecy prefix_leaf YeeV body_aa).
Example ordinary_copy_sites:filter Yeeh sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then[YbwY;snd YbwZ;panLang.Const(n2w 32)]else[YbwX;fst YbwZ;panLang.Const(n2w 20)].
Lemma Yeei {F}(s:state 64 F)keys k high vs dv nv:Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->Ybwb keys k ->extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,copy_args high=d::rest ->Yee8 d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold Ybwb in Room;change heapEnd with 33806089704 in Room.
set(base:=YgW keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,YgW;rewrite word_mul_n2w;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s YbwX=Some(ValWord base))by(exact(Yvc s _ _ _ _ _ Keys K)).
assert(E:eval s YbwY=Some(ValWord(base+n2w 20)%w)).
{ unfold YbwY;cbn[eval extra.OPT_MMAP];unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)eqn:Src end;cbn[eval];intros V A N;try discriminate V;injection V as<-;cbn[nth_error]in A,N;injection A as<-;injection N as<-.
all:split;[intros d rest x ak[= <- <-] [= <-]Ak;unfold Ya in Keys;rewrite Keys in Ak;injection Ak as<-;lia|change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->List.In q sites_aa ->YN q(strlit "memcpy")args ->memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Yeeh q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeeh sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high& ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys&k&Keys&K&Room).
exact(Yeei u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qb1M.
Module QLP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX QbE QIZ QoC QVQ QVe QEs QY QaR QbN Qab QaJ.
Theorem Yeej {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u ->exists iter ls rv last,reached QG.entry_call start YdM iter/\reached YdM iter YLa u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Ym3 ls One/\ evaluate(Ym3,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ Yl u=Yl last/\clock u=clock last.
Proof.
intros M Site;destruct(YeO _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YlU[seq_second;seq_first]Ycoc _ _ _ _ _ YLa iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.
Lemma active_transaction_iteration {F}(s:state 64 F):Yan tx_guard s=true ->reached Yen s YdM(dec_clock s).
Proof.
intros Active;unfold Yan in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start Ym3 u ->evaluate(Ym3,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma Yeek init head j:mapped start ->reached QG.entry_call start(Seq Yen YfA)init ->earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(Ycos _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start Yen prior)by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(Ye9o I Frame start lower Decode Body(dec_clock prior)s M Iter H0 Cut).
apply(Frame prior(dec_clock prior)eq_refl);apply(IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem Yeel en:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(Ycoj start en M Root)as(u&Site&Called&_).
assert(Fen:Yl en=Yl u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yeej start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(Yeek init head j M R Hist T(Seed init R))as Ih.
assert(Rd:reached QG.entry_call start Ym3(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
exact(Frame last en(eq_trans Fen Fu)Iz).
Qed.
End Prefix.
End QLP.
Module QJh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 QvU QvZ Qeo Qdr QeW QpQ Qhu Qg5 QcR Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbM Qbh QbA Qcy Qde QbC Qa0 QaT QcJ Qbk QdC Qau Qar Qay Qat Qck Qab QU Qac QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Lemma Yeem {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra(regions:word 64->N->Prop)hp next:YcH bs pl rows n bo arr tx log buf extra en ->Ya2 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) -> (forall b len,regions b len ->extra b len \/ (88<=w2n b/\24<=len/\w2n hp<=w2n b/\w2n b+len<=w2n next)) ->YcH bs pl rows n bo arr tx log buf regions last.
Proof.
intros(G&Bounds&ExtraApart)Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in*.
destruct G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaU last bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yd1 last next owns(old++fresh)).
{ apply(YxZ en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydn en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybz;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+intros top H b len E;unfold Yn in H;rewrite Stop in H;injection H as<-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+intros top os fs H B T Gr' item I.
destruct(YqQ last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_&_&Above&_)].
*exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
*pose proof(Ydn en hp item d size(proj1(proj1 Gr item I))Seg).
unfold YU;lia.
Qed.
Lemma Y1N {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:YcH bs pl rows n bo arr tx log buf extra en ->Ya2 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->YcH bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(Yeem en last bs pl rows n bo arr tx log buf extra extra hp next L G H T Grow Dom Byte Old(fun _ _ R=>or_introl R)).
Qed.
Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcH bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YA b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkD en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeCa input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Yvq en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeCd input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd5n input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y1N en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros b len a E[L H];destruct(EF b len E)as(A&B).
specialize(Bounds hp(proj1 Dir)b len E);apply Keep;lia.
Qed.
Import Qag QT Qj3 QiT.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma Yeen:keeps_key YaF Ytk optional=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcH bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcH bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yeen Here));exact Nib.
Qed.
End QJh.
Module Qb1N.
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
Import QG QJ Qav Qbo QQ QtB Qan QlJ Qcm Qlq QEG QxT QIA QaX QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example early_sender_exclusion:forallb(YaG YeRv YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeeo {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YeRv YKB a=true ->YeRv p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaS _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yeep {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YeRv p=true ->reached QG.entry_call s p u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yeeo Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yeeo Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yeeo YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qag.
Theorem Yeeq {F}(start alloc u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YD6 alloc ->reached YD6 alloc p u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M B At Path;destruct(Yeep start alloc YD6 M B eq_refl At)as(S&P&Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb5;rewrite(proj2(Yaj _ _ Cs _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_st")YUR YD6=true)Path)), (proj2(Yaj _ _ Cp _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_pad")YUR YD6=true)Path));auto.
Qed.
Theorem Yeer {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M B Site;destruct(YeO _ _ _ _ start u recovery_sender_route(proj1 M)Site)as(s&At&p&z& [= <-] &Edge&_& <-).
exact(Yeeq start s z sender_body M B At(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
Qed.
End Qb1N.
Module Qb1O.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcm Qad QT QaN QaD QaY Qaz QU QlJ QfB QrD QaP Qbb.
Local Opaque evaluate Yi.
Import QEX Qaen QwB.
Definition Yees:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition Yeet:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq YbIs(panLang.Return(panLang.Const(n2w 0))).
Definition Yeeu:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma Yeev {F} (s t:state 64 F)st pad frontier:code s=Yi ->Yb5 s st pad frontier ->evaluate(Yees,s)=(None,t) ->Yb5 t st pad frontier.
Proof.
intros C(S&P&Bound)E;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb5;rewrite(Yap _ _ Cs(Yees,s)C eq_refl _ _ E), (Yap _ _ Cp(Yees,s)C eq_refl _ _ E);auto.
Qed.
Import QaWZ Qdk.
Theorem Yeew {F} (s t:state 64 F)tx cid hp sender st pad frontier ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender -> (forall(entry last:state 64 F)value,reached YbIi s YbIj entry ->code entry=Yi ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 72))) ->Yb5 entry st pad frontier ->evaluate(YbIj,entry)=(Some(panSem.Return value),last) ->holds frame(memory entry) ->holds frame(memory last)) ->evaluate(YbIi,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(YcmQ s t(strlit "pk")72 YbIl hp ret C Hp Hi ltac:(discriminate)eq_refl E)as(u&last&AtTag&Tail&Cu&Mark&Pk&Mu&Gu&Space&Cap&Names&Gt&Mt&_).
destruct(YdE Yeeu YbIk u last ret(fun a b v R=>Y2U Yeeu eq_refl a b _ R)Tail)as(v&Tag&Calls).
destruct(YFR(local_arg "pk")_ u v hp(w2n hp)1 Pk ltac:(lia)Tag)as(Lv&Gv&W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame(memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag)Cu).
assert(Lay:Yb5 v st pad frontier).
{ destruct Layout as(St&Pad&Rest);unfold Yb5;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=Yac hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next))by(rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(YaE Yees(Seq Yeet release_return)v last ret eq_refl Calls)as(z&Pub&Suffix).
pose proof(Yeev v z _ _ _ Cv Lay Pub)as Lz.
pose proof(Yh8 _ _ _ _ Pub)as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub)Cv)as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(YbM _ _ _ _ _ Pub Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Rcall:reached YbIi s Yees v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached YbIi s pc(set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(Ykw _ _ _ _ Pub)]]]. }
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:Ya v(strlit "chain_id")cid)by(unfold Ya;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:Ya v(strlit "pk")hp)by(unfold Ya;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs)in A.
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Tv,Iv,(Ybh _ _ _ _ Pv)in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(YbIj,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
split;[exact(YdMz entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as(Hz&Oz).
destruct(YaE Yeet release_return z last ret eq_refl Suffix)as(y&Address&Final).
pose proof(Yh8 _ _ _ _ Address)as La.
assert(Oy:holds frame(memory y)).
{ destruct(YbM _ _ _ _ _ Address Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Pz:Ya z(strlit "pk")hp)by(unfold Ya;rewrite Lpub,Lv;exact Pk).
assert(Outz:Ya z(strlit "out20")sender)by(unfold Ya;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Pz,Outz in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(Yh guestFn_sender_address_from_public_key,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
refine(YbIv entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia)Run frame Above _ _ Oz).
- unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K[_ Over];specialize(Below k K);lia. }
destruct(YaE YbIs _ y last ret eq_refl Final)as(end_&Release&Ret).
assert(My:Ya y(strlit "mark")hp)by(unfold Ya;rewrite La,Lpub,Lv;exact Mark).
destruct(YdMx y end_ hp(eq_trans(evaluate_code_invariant _ _ _ _ Address)Cz)My Release)as(Ptr&Mem).
destruct(Ymd end_ last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qb1O.
Module Qb1P.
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
Import QT QJ QEX Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QIt QH8 QmY Qrx Qas QQ Qac QCG Qf7 Qcm QaY QeT QaP QU.
Definition Yeex {F}(en:state 64 F) (a:word64) :=forall u,reached YbIj en YbDy u ->exists hp fp sp,YaH u hp fp sp/\YbA hp fp sp/\w2n a+8<=w2n hp.
Definition Yeey {F}(en:state 64 F) (a:word64) :=forall u,reached YbIj en hash_body u ->exists st pad frontier out n,Yb5 u st pad frontier/\w2n frontier<=w2n a/\ Ya u(strlit "out")out/\Ya u(strlit "n")n/\w2n a+8<=w2n out/\w2n out+32<=dimword 64.
Definition Yeez {F}(en:state 64 F) (a:word64) :=forall u t rv,reached YbIj en Y45 u ->evaluate(Y45,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Theorem Yef0 {F}(en z:state 64 F)a rv:mapped en ->Yeex en a ->Yeey en a ->Yeez en a ->evaluate(YbIj,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(YeRN en z a rv(proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeRL in Ok;apply existsb_exists in Ok as(nm&In&Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_tx_encode_generic);destruct(Enc _ At)as(hp&fp&sp&Ar&Ord&Low).
destruct(YchD u t hp fp sp v Mu Ar Ord Body)as(next&_&_&_&Frame);exact(Frame a Low).
- lookup_merge_table_body Look(Yh guestFn_keccak256);destruct(Hash _ At)as(st&pad&frontier&out&n& (St&Pad&Ast&Apad&Bs&Bp) &Low&Out&Len&Disj&Fit).
rewrite<-(n2w_w2n n)in Len.
apply(Ybmo u t st pad out(w2n n)v(proj1 Mu)St Pad Out Len(w2n_lt n)Ast Apad ltac:(pose proof(w2n_lt a);lia)ltac:(pose proof(w2n_lt a);lia)Fit Body(Yi6 a(memory u a))).
+unfold YyR,Yiy,Yn5;cbn[Yi6 cells];repeat split;intros x Eq Over;subst x;lia.
+reflexivity.
- lookup_merge_table_body Look(Yh guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qb1P.
Module Qb1Q.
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
Import QT QJ QEX Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QQ Qac Qcm QaP QU Qb1O Qb1P Qad.
Theorem Yef1 {F}(s t:state 64 F)tx cid hp sender st pad frontier(a:word64)rv:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb5 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender -> (forall entry,reached YbIi s YbIj entry ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->Yeex entry a/\Yeey entry a/\Yeez entry a) ->evaluate(YbIi,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(Yeew s t tx cid hp sender st pad frontier rv(Yi6 a(memory s a)) (proj1 M)Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc&Hash&Curve).
change(memory last a=memory s a);rewrite(Yef0 entry last a v(path_mapped _ _ _ _ M At)Enc Hash Curve Body);exact Own.
Qed.
End Qb1Q.
Module QV3.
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
Import QJ QxT QaX QU QN QT Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEX QbJ.
Definition Yef2:exp 64:=match sender_body with Seq(panLang.Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition YCy:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id") [Var Local(strlit "tx");Yef2;Var Local(strlit "sender")].
Definition Yef3:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq YCy Yef3.
Proof. reflexivity. Qed.
Lemma Yef4(v c:panSem.v 64) (sender:word64)pc ls sh:lookup_code Yi(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->pc=YbIi/\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\ FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP Yi(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(YbIi,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(YfC v(eq_sym V))as[tx ->];destruct(YfC c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qdk.
Theorem Yef5 {F}(s t:state 64 F)sender:code s=Yi ->Ya s(strlit "sender")sender ->evaluate(YCy,s)=(None,t) ->exists en last rv tx cid,reached YCy s YbIi en/\ evaluate(YbIi,en)=(Some(panSem.Return rv),last) /\ Ya en(strlit "tx")tx/\Ya en(strlit "chain_id")cid/\Ya en(strlit "out20")sender/\ globals en=globals s/\memory en=memory s/\memory t=memory last/\globals t=globals last.
Proof.
intros C Send E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(R:reached YCy s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");Yef2;Var Local(strlit "sender")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s Yef2)as[c|];[|discriminate];injection Args as<-.
rewrite C in Look;destruct(Yef4 v c sender _ _ _ Look)as(-> &tx&cid&Tx&Id&Out).
exists(set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QV3.
Module Qb1R.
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
Import QT QN QJ Qav Qac QQ Qas Qcj Qai Qc4 QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QmY.
Definition Yef6(p:prog 64):=match p with DecCall k _ f _(DecCall l _ g _ _)=>bool_decide(k=strlit "bound") &&bool_decide(f=strlit "tx_encode_bound") &&bool_decide(l=strlit "buf") &&bool_decide(g=strlit "alloc")|_=>false end.
Import Qdl QeZ Qdn Qd4 QV3 QEX Qb1P Qgq ProtectedGlobal QxT.
Example generic_encoder_outside_writers:forallb(YaG Yef6 Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:YDZ YCy=true.
Proof. vm_compute;reflexivity. Qed.
Import Qae Qad.
Theorem Yef7 {F}(start s t pk:state 64 F)lower hp a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCy,s)=(None,t) ->lower<=clock t ->Yn s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->reached YCy s YbIj pk ->Yeex pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start YCy s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(Yw5 _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:Y7 u).
{ eapply(Yld Yef6 start u YbDy lower);try eassumption;try reflexivity;try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:Yj9(Ylb(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(YpF Yef6 YCy s u YbDy(w2n a+8)generic_encoder_outside_writers(proj1(path_mapped _ _ _ _ Map Recovery))sender_call_floor_check Floor Here eq_refl)as(next&Ptr&Bound).
destruct Arenas as(cap&fp&sp&Pointers&Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as<-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qb1R.
Module Qb1S.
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
Import QJ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ QaY Qaf Qc7 QcB QV3.
Definition Yef8(p:prog 64):=match p with|Dec k One(Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i") |_=>false end.
Definition Yef9(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:YAK Yef8 Ymm Yef9/\Yef8 hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YefA(vs:list(panSem.v 64))pc ls sh:lookup_code Yi(strlit "keccak256")vs=Some(pc,(ls,sh)) ->exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[=_<- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(YfC n(eq_sym N))as[len ->];destruct(YfC out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem YefB {F}(s u:state 64 F):code s=Yi ->reached YCy s hash_body u ->exists dst n,Ya u(strlit "out")dst/\Ya u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D&P) &Hit).
destruct(Ygd Yef8 Ymm Yef9 D P YCy s u hash_body C eq_refl eq_refl At Hit)as(p&v&Seen&_& [No|(f&args&ls&rt&Fn&_& (vs&A&Look&_) & ->)]);[discriminate|].
unfold Yef9 in Fn;apply bool_decide_spec in Fn;subst f;rewrite(YJ _ _ C _ _ Seen)in Look.
destruct(YefA _ _ _ _ Look)as(n&out&N&O);exists out,n;exact(conj O N).
Qed.
End Qb1S.
Module Qb1T.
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
Import QG QJ Qav Qbo Qaf QN QT Qad Qax QU Qd6 QfB Qak Qbw QEX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YefC {F} mark allow k sh f args b target(s dest:state 64 F):forallb(YaG mark allow)(functions guestAst)=true ->code s=Yi ->mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->reached(DecCall k sh f args b)s target dest ->exists pc ls rt v z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let bound:=set_var k v(set_locals(locals s)z)in child_run(DecCall k sh f args b)s b bound/\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaS mark allow Closed _ _ _ _(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition YefD(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem YefE {F} mark target key size tail(s dest:state 64 F)hp:forallb(YaG mark YefD)(functions guestAst)=true ->mark(YbIh key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->mark target=true ->size<dimword 64 ->code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached(YbIh key size tail)s target dest ->exists u,reached(YbIh key size tail)s tail u/\reached tail u target dest/\ Ya u key hp/\w2n hp+size<=w2n(Yac hp(n2w size))<=w2n Yy.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(YefC _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)as(pc&ls&rt&val&z& (args&A&L&_) &Run&Edge&Tail).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOe L)as ->.
destruct(Ymd(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
destruct(YefC _ _ _ _ _ _ _ _ _ _ Closed(C:code bound=Yi)Off2 eq_refl Hit Tail)as(pc2&ls2&rt2&v&mid& (vs&Args&Look&_) &Body&Edge2&After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdU(set_locals ls2(dec_clock bound))mid(n2w size)v C Arg Body)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb1T.
Module Qb1U.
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
Import QG QJ Qav Qbo QaX QU QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEX QbJ QaY Qaf Qbo Qav Qb1S Qb1T.
Definition YefF(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) ["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(YaG Yef8 YefF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YefG:=Yh guestFn_signature_recovery_parameters.
Definition YefH:=match YbIm with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YefI(v c:panSem.v 64)(hp:word64)pc ls rt:lookup_code Yi(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->pc=YefG/\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP Yi(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(YefG,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem YefJ {F}(en u:state 64 F)hp:code en=Yi ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached YbIj en hash_body u ->exists entry,reached YbIj en YefG entry/\reached YefG entry hash_body u/\ Ya entry(strlit "out_hash")hp/\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy.
Proof.
intros C Hp Top At.
destruct(YefE Yef8 hash_body(strlit "h")32 YbIm en u hp ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s&Seen&Path&H&Fit).
pose proof(YJ _ _ C _ _ Seen)as Cs.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters") [Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]YefH)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as<-.
rewrite Cs in Look;destruct(YefI v c hp _ _ _ Look)as(-> &Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(YaS Yef8 YefF nonhash_recovery_closed _ _ _ _(YJ _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)) (eq_refl:excludes_site Yef8 YefF YefH=true)Tail)as No;discriminate No.
Qed.
End Qb1U.
Module Qb1V.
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
Import QG QJ Qav Qbo QaX QbE QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ Qbo Qav QaO QY QbE.
Section Trace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=if stop p then true else if target p then false else if excludes_site target allow p then true else match p with|Seq a b=>trace_local a&&framed key a&&trace_local b|If _ a b=>trace_local a&&trace_local b|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k))&&trace_local b|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(YaG target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition YefK p s:=exists q u,stop q=true/\reached p s q u/\reached q u dst last/\FLOOKUP(locals u)key=Some value.
Lemma YefL p s q u:child_run p s q u ->YefK q u ->YefK p s.
Proof. intros Edge(b&t&S&At&To&K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma YefM p s:code s=Yi ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->YefK p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn[trace_local]in Check;lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex; [pose proof(YaS _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(Ya4 _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Tail)];[rewrite Eq in T;congruence|];apply(YefL _ _ _ _ Edge);pose proof(YfB _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4s _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+apply IHp1;assumption.
+apply IHp2;try assumption;erewrite Ybf;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with|- YefK(if ?cond then _ else _)_=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaS _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+apply IHp;try assumption;change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4s _ _ _ _ Diff);exact K.
Qed.
End Trace.
Section WordTrace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition YefN:=YefK stop key dst last(ValWord w).
Hypothesis Closed:forallb(YaG target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma YefO p s:code s=Yi ->trace_local target stop allow key p=true ->Ya s key w ->reached p s dst last ->YefN p s.
Proof. exact(YefM target stop allow key dst last(ValWord w)Closed Hit p s). Qed.
End WordTrace.
End Qb1V.
Module Qb1W.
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
Import QG QJ Qbo QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ QaY Qbo.
Import list.
Lemma YefP {F}(s:state 64 F)args k(w:word64)vs:Ya s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma YefQ(ps:list(varname*shape))(us:list(panSem.v 64))k sh v fm:List.length ps=List.length us ->FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t]ps IH];intros[|u us]fm E;try discriminate E.
- change(FLOOKUP(fm|+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us(fm|+ (n,u)));cbn in E;lia.
Qed.
Definition YefR(discard:bool)f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma YefS {F}(s dest:state 64 F)discard f args key(w:word64)target ps k body rt:code s=Yi ->Ya s key w ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->YefR discard f(args++[Var Local key])<>target ->reached(YefR discard f(args++[Var Local key]))s target dest ->exists en,reached body en target dest/\Ya en k w/\code en=Yi.
Proof.
intros C K Len Fn Ne Path;destruct(Ya4 _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f(args++[Var Local key])q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls&sh& (vs&Args&Look&_) & ->).
destruct(YefP s args key w vs K Args)as(us& -> &N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply YefQ;lia|exact C]].
Qed.
End Qb1W.
Module Qb1X.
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
Import QJ Qav Qbo QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ QaY Qaf Qbo Qav Qb1S Qb1U Qb1V Qb1W.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition YefT:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition YefU k:=strlit(match k with|Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition YefV k:=Yh(match k with|Signpre155=>guestFn_signing_hash_pre155|Sign155=>guestFn_signing_hash_155|Sign2930=>guestFn_signing_hash_2930|Sign1559=>guestFn_signing_hash_1559|Sign4844=>guestFn_signing_hash_4844|Sign7702=>guestFn_signing_hash_7702 end).
Definition YefW k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition YefX k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition YefY k:=YefR true(YefU k)(YefW k++[local_arg "out_hash"]).
Definition YefZ(p:prog 64)k:=match p with|panLang.Call(Some(None,None))f[Var Local x;Var Local o]=>match k with Sign155=>false|_=>bool_decide((f,x,o)=(YefU k,strlit "tx",strlit "out_hash"))end|panLang.Call(Some(None,None))f[Var Local x;Var Local c;Var Local o]=>match k with Sign155=>bool_decide((f,x,c,o)=(YefU k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end|_=>false end.
Definition Yefa(p:prog 64):=existsb(YefZ p)YefT.
Definition Yefb:=Yh guestFn_tx_signing_hash_mode.
Definition Yefc k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition Yefd:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition YdOe:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition Yefe:=YefR true(strlit "keccak256")(YdOe++[local_arg "out"]).
Definition Yeff(p:prog 64):=match p with|panLang.Call(Some(None,None))f[RField i(Var Local x);RField j(Var Local y);Var Local o]=>bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out")) |_=>false end.
Example signing_argument_routes:trace_local Yef8 Yefa YefF(strlit "out_hash")YefG=true/\ trace_local Yef8 Yeff YefF(strlit "out")Yefb=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yefg p:Yefa p=true ->exists k,p=YefY k.
Proof.
unfold Yefa;intros Found;apply existsb_exists in Found as(k&_&Found);exists k.
destruct k;unfold YefZ in Found;repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma Yefh p:Yeff p=true ->p=Yefe.
Proof.
unfold Yeff;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition Yefi(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma Yefj {F}(en u:state 64 F):code en=Yi ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(Ya4 _ _ _ _ At)as[(_& <-)|(q&t&Edge&Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(YaS Yef8 Yefi ltac:(vm_compute;reflexivity)rest _ hash_body u(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as No;discriminate No.
Qed.
Theorem Yefk {F}(en u:state 64 F)hp:code en=Yi ->Ya en(strlit "out_hash")hp ->reached YefG en hash_body u ->Ya u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants&Hash).
destruct(YefO _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Yef8 hash_body=true)_ _ C Variants Out At)as(p&caller&Choice&Site&To&Bound);destruct(Yefg p Choice)as(k& ->).
pose proof(YJ _ _ C _ _ Site)as C1.
destruct(YefS caller u true(YefU k)(YefW k)(strlit "out_hash")hp hash_body(YefX k)(strlit "out")(YefV k)One C1 Bound ltac:(destruct k;reflexivity)ltac:(destruct k;vm_compute;reflexivity)ltac:(discriminate)To)as(wrapper&W&H&Cw).
assert(Route:YefV k=YefR false(strlit "tx_signing_hash_mode")(Yefc k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(YefS wrapper u false(strlit "tx_signing_hash_mode")(Yefc k)(strlit "out")hp hash_body Yefd(strlit "out")Yefb One Cw H eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)W)as(mode&R&O&Cm).
destruct(YefO _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:Yef8 hash_body=true)_ _ Cm Hash O R)as(q&call&Mark&Where&Go&V).
apply Yefh in Mark;subst q.
destruct(YefS call u true(strlit "keccak256")YdOe(strlit "out")hp hash_body[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(YJ _ _ Cm _ _ Where)V eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)Go)as(entry&E&Dst&Ce).
rewrite(Yefj entry u Ce E);exact Dst.
Qed.
End Qb1X.
Module Qb1Y.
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
Import QG QJ Qav QQ Qan Qcm QxT QIA QaX QU QN QT Qad Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ Qb1N Qb1P QV3 QY QEX.
Import Qb1R ProtectedGlobal.
Import Qb1X Qb1U Qb1S Qaf Qdl Qdn Qd4 Qc4 Qav.
Definition Yefl(p:prog 64):=match p with DecCall _ _ f[] (DecCall k _ g _ _)=>bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(YaG Yefl Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaY Qae Qad.
Theorem Yefm {F}(start s pk:state 64 F)hp a:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->reached YCy s YbIj pk ->Yeey pk a.
Proof.
intros Map Base Seen Heap(Below&Limit)Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(YefB s u Code Here)as(dst&n&Dst&Len).
assert(Floor:Yj9(Ylb(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(YpF Yefl YCy s pk YbIj(w2n a+8)public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf&Buf&Gap&Fit).
pose proof(YJ _ _ Code _ _ Public)as Cp.
destruct(YefJ pk u buf Cp Buf Fit At)as(entry&From&To&Out&Size).
pose proof(Yefk entry u buf(YJ _ _ Cp _ _ From)Out To)as Same.
unfold Ya in Dst,Same;rewrite Dst in Same;injection Same as<-.
assert(Layout:Yb5 u Yc2 Yc1 YG).
{ destruct(YeO _ _ _ _ start s recovery_sender_route(proj1 Map)Seen)as(alloc&Visit&p&ready& [= <-] &Edge&_& <-).
eapply(Yeeq start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists Yc2,Yc1,YG,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(Yac dst(n2w 32)));lia.
Qed.
End Qb1Y.
Module Qb1Z.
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
Import QG QJ Qav Qaf QN QT Qad Qax QU Qbw QbE.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahZ QaX Qayo Qdl Qd4 Qdn QeZ Qc4 QG.
Theorem Yefn {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F)low:let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->branch_slot_route key ds tail=true ->alloc_mark site=true ->forallb(YaG alloc_mark Qc4.writer_family)(functions guestAst)=true ->YDZ root=true ->size<dimword 64 ->code start=Yi ->reached QG.entry_call start root initial ->Yj9(Ylb low)initial ->reached root initial goal last ->exists b,Ya last key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(YdXG _ _ _ _ _ _ _ _ U Safe C Begin At)as(s&Seen&q&u&D&E&Tail).
change(Some tail=Some q)in D;injection D as<-.
pose proof(YJ _ _ C _ _ Begin)as Ci;pose proof(YJ _ _ Ci _ _ Seen)as Cs.
destruct(YpF alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b&Hp&Low&High).
destruct(YlU _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc&ls&rt&val&t& (vs&Args&Look&_) &Run&En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
rewrite Cs in Look;destruct(Yd8 _ _ _ _ _ _ _ _ Yex Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdU(set_locals ls(dec_clock s))t(n2w size)val Cs Arg Run)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold Ya;rewrite(YeS4 _ _ _ _ _ _ _(proj2 U)Slot(YfB _ _ _ _ Cs E)Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qb1Z.
Module Qb1a.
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
Import QG QJ Qav QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahZ QaX Qayo Qd4 Qdn Qc4 QG Qb1Z QV3 QH8 Qdb QIm QaKk.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition Yefo(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition Yefp(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition Yefq(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition Yefr(k:point_use):=match k with normalize_sum=>Yh guestFn_ec_mul2|_=>Y45 end.
Definition Yefs k:=match find_binding(Yefo k)(Yefr k)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yeft k(p:prog 64):=match p with|panLang.Call _ f(Var Local x::_)|DecCall _ _ f(Var Local x::_)_=>bool_decide(f=Yefq k/\x=Yefo k)|_=>false end.
Definition Yefu k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=Yefo k)|_=>false end.
Definition Yefv k:=List.hd[](lexical_paths(Yeft k)(Yefs k)).
Definition Yefw k:=lexical_at(Yefv k)(Yefs k).
Example point_use_routes k:unique_route(binding_tail::Yefv k)(Yeft k)(DecCall(Yefo k)One(strlit "alloc")[Const(n2w 96)](Yefs k))(Yefw k) /\ route_root_checks(binding_tail::Yefv k)(Yeft k)YCy=true/\ branch_slot_route(Yefo k)(Yefv k)(Yefs k)=true/\ forallb(YaG(Yefu k)Qc4.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Yefx {F} k(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s(Yefw k)u ->exists b,Ya u(Yefo k)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(Yefn YCy(Yefv k)(Yeft k)(Yefu k)(Yefo k)96(Yefs k)(Yefw k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qb1a.
Module Qb1b.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qd4 Qdn Qc4 QG QV3 QcB Qaq QaV QDt QIm Qb1a.
Import list.
Lemma Yefy(names:list varname)(args:list(panSem.v 64))tab k:forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab|++ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros[|v vs]tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab|+ (x,v)) |++ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma Yefz {F}(s:state 64 F)f arg rest k(b:word64)ps sh body rt pc ls r:code s=Yi ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->FLOOKUP Yi f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D(vs&A&L&_);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as<-|discriminate].
rewrite C in L;destruct(Ycr7 _ _ _ _ D _ _ _ _ L)as(_& ->);unfold Ya.
change(FLOOKUP((FEMPTY|+ (k,ValWord b)) |++ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite Yefy by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition Yeg0 wide:=if wide:bool then Yh guestFn_ec_mul2 else Yh guestFn_ec_to_affine.
Definition Yeg1 wide:=strlit(if wide:bool then "out" else "pt").
Definition Yeg2 wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition Yeg3 wide(p:prog 64):=if wide:bool then match p with|Seq(panLang.Call _ f[Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end else match p with Dec k _(panLang.Load _(Op asm.Add[Var Local n;Const w]))(DecCall d _ g _(Seq _(DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64/\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition Yeg4 wide(p:prog 64):=Yeg3 wide p.
Definition Yeg5 wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Yeg2 wide)|_=>false end.
Example point_body_origins wide:forallb(Yrh(Yeg4 wide)(fun f=>bool_decide(f=Yeg2 wide)))(functions guestAst)=true/\ forallb(YaG(Yij(Yeg4 wide)(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YeI(Yeg5 wide)YCy=(if wide then[Yefw multiply_out]else[Yefw normalize_sum;Yefw normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]); (strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma Yeg6 {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(Yefo k)b ->YN(Yefw k)(Yefq k)args ->QJ.entry_call s(Yefq k)args(Yeg0(match k with multiply_out=>true|_=>false end))ls rt ->Ya(set_locals ls(dec_clock s))(Yefp k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_<-].
- eapply(Yefz s(strlit "ec_mul2")(Var Local(strlit "pq"))_ _ _ multiparameters One(Yh guestFn_ec_mul2)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Yefz s(strlit "ec_to_affine")(Var Local(strlit "pq"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(Yefz s(strlit "ec_to_affine")(Var Local(strlit "sum"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem Yeg7 {F}wide(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s(Yeg0 wide)u ->exists b,Ya u(Yeg1 wide)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Ygd(Yeg4 wide)(fun _=>false)(fun f=>bool_decide(f=Yeg2 wide))D Parents YCy s u(Yeg0 wide)Cs ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Yeg5 wide p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[Yeg5];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(Yefw ?k)_=>destruct(Yefx k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(Yeg6 k st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End Qb1b.
Module Qb1c.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qd4 Qdn Qc4 QG Qb1Z QV3 QH8 QcB Qaq QaV QDt Qdb.
Definition Yeg8:=match find_binding(strlit "okr")Y45 with Some b=>b|None=>Skip end.
Definition Yeg9(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition YegA(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition YegB(p:prog 64):=match p with Dec k _(Var Local x)_=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition YegC(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:unique_route[binding_tail]Yeg9(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]Yeg8)Yeg8/\ forallb(YaG YegA Qc4.writer_family)(functions guestAst)=true/\ forallb(Yrh YegB YegC)(functions guestAst)=true/\ forallb(YaG(Yij YegB(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YeI Yeg9 YCy=[Yeg8].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YegD(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>YegC f|_=>false end.
Example all_decompress_callers:YeI YegD YCy=[Yeg8].
Proof. vm_compute;reflexivity. Qed.
Lemma YegE {F}(s:state 64 F)args ls rt b:code s=Yi ->Ya s(strlit "pr")b ->YN Yeg8(strlit "secp256k1_decompress_r")args ->QJ.entry_call s(strlit "secp256k1_decompress_r")args(Yh guestFn_secp256k1_decompress_r)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call(vs&Args&Look&_).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_<-];cbn[OPT_MMAP eval]in Args;unfold Ya in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yh guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Ycr7 _ _ _ _ D _ _ _ _ Look)as(_& ->);reflexivity.
Qed.
Theorem YegF {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Ygd YegB(fun _=>false)YegC Decl Parents YCy s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YegD p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(Yefn YCy[]Yeg9 YegA(strlit "pr")96 Yeg8 Yeg8 start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(YegE st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
End Qb1c.
Module Qb1d.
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
Import QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qeg Qb1b QoA Qc4 Qav.
Example multiplication_entry_observed:forallb(YaG(Yeg4 true)Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qb1d.
Module Qb1e.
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
Import QG QJ Qav Qaf QN QT Qad QU QEX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahZ QaX Qayo Qd4 Qdn Qc4 QG Qb1Z QV3 QH8 Qdb QIm QaKk QoA.
Inductive emission_link:=Y2n|public_curve|emit_x|emit_y.
Definition YegG k:=match k with Y2n=>YbIi|public_curve=>YbIj|_=>Y45 end.
Definition YegH k:=match k with Y2n=>match find_binding(strlit "pk")YbIi with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>YegG k end.
Definition source_slot k:=strlit(match k with Y2n=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition YegI k:=strlit(match k with Y2n=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition YegJ k(p:prog 64):=match k,p with|Y2n,panLang.Call _ f[Var Local tx;Var Local cid;_]=>bool_decide(f=YegI k/\tx=strlit "tx" /\cid=strlit "chain_id") |public_curve,DecCall _ _ f[_;_;_;_;Var Local o]_=>bool_decide(f=YegI k/\o=strlit "out64") |emit_x,panLang.Call _ f[Var Local x;_]|emit_y,panLang.Call _ f[Var Local x;_]=>bool_decide(f=YegI k/\x=strlit(match k with emit_y=>"qy"|_=>"qx" end)) |_,_=>false end.
Definition YegK k:=List.hd[](lexical_paths(YegJ k)(YegH k)).
Definition YegL k:=lexical_at(YegK k)(YegH k).
Definition YegM(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:unique_route(binding_tail::YegK Y2n)(YegJ Y2n) (DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](YegH Y2n))(YegL Y2n) /\ route_root_checks(binding_tail::YegK Y2n)(YegJ Y2n)YCy=true/\ branch_slot_route(strlit "pk")(YegK Y2n)(YegH Y2n)=true/\ forallb(YaG YegM Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:unique_route(YegK k)(YegJ k)(YegH k)(YegL k) /\ route_root_checks(YegK k)(YegJ k)YCy=true/\branch_slot_route(source_slot k)(YegK k)(YegH k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YegN {F}(start s t:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s(YegL Y2n)t ->exists b,Ya t(strlit "pk")b/\low<=w2n b/\w2n b+72<=w2n Yy.
Proof.
intros C R H P;destruct key_buffer_routes as(U&S&K&Cl).
exact(Yefn YCy _ _ _(strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity)eq_refl C R H P).
Qed.
Theorem YegO {F} k(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YCy s ->reached YCy s(YegL k)t ->exists en,reached YCy s(YegH k)en/\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U&Safe&Slot).
destruct(YdXG _ _ _ _ _ _ _ _ U Safe C R P)as(en&From&Way);exists en;split;[exact From|].
exact(YeS4 _ _ _ _ _ _ _ U Slot(YJ _ _(YJ _ _ C _ _ R)_ _ From)Way).
Qed.
End Qb1e.
Module Qb1f.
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
Import QJ QG QT QN QU QDt Qb1W.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Lemma YegP {F}(s:state 64 F)args e(w:word64)vs:eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma YegQ {F}(s:state 64 F)f args e(b:word64)ps k body rt pc ls sh:code s=Yi ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D(vs&A&Look&_);destruct(YegP s args e b vs V A)as(us& -> &N).
rewrite C in Look;destruct(Ycr7 _ _ _ _ D _ _ _ _ Look)as(_& ->);apply YefQ;lia.
Qed.
End Qb1f.
Module Qb1g.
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
Import QG QJ QN QT QU QEX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qc4 QG QH8 Qaq QIm Qb1e Qb1f QoA.
Definition YegR k:=match YegL k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[]end.
Definition YegS k:=List.removelast(YegR k).
Definition YegT k:=match k with Y2n=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with Y2n|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(YegT k))]|_=>Var Local(source_slot k)end.
Definition YegU k(b:word64):=match k with Y2n|emit_y=>(b+n2w(YegT k))%w|_=>b end.
Definition YegV k:=match k with Y2n=>YbIj|public_curve=>Y45|_=>YdN4 end.
Definition YegW k:=strlit(match k with Y2n=>"out64"|_=>"out" end).
Definition YegX k:=let word4:=Comb[One;One;One;One]in match k with Y2n=>[(strlit "tx",One);(strlit "chain_id",One)] |public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)] |_=>[(strlit "a",word4)]end.
Example link_dispatch k:YegR k=YegS k++[link_value k] /\List.length(YegX k)=List.length(YegS k) /\ FLOOKUP Yi(YegI k)=Some(YegX k++[(YegW k,One)],(YegV k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma YegY {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(source_slot k)b ->YN(YegL k)(YegI k)args ->QJ.entry_call s(YegI k)args(YegV k)ls rt ->Ya(set_locals ls(dec_clock s))(YegW k)(YegU k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A&L&Fn).
assert(Args:YegR k=args)by(destruct k;exact(proj2 Call)).
rewrite<-Args,A in Ent;refine(YegQ s(YegI k)(YegS k)(link_value k)_(YegX k)_ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value YegU YegT eval OPT_MMAP];unfold Ya in H;rewrite H;reflexivity.
Qed.
End Qb1g.
Module Qb1h.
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
Import QG QJ Qav Qaf QN QT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qc4 QG QV3 QH8 QcB Qaq QaV QY QIm Qb1e Qb1g QoA.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition YegZ stage:=match stage with public_stage=>Y2n|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition Yega stage:=match stage with emitter_stage=>Y45|_=>YCy end.
Definition Yegb stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[YegZ stage]end.
Definition Yegc stage(p:prog 64):=match stage,p with|public_stage,DecCall _ _ f[] (DecCall k _ g _(DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters") |curve_stage,DecCall k _ f _(Seq _(DecCall d _ g[_;panLang.RStruct(Const w::_)]_))=>bool_decide(w=n2w 13822214165235122497/\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt") |emitter_stage,Seq(If _(DecCall k _ f[RField i(Var Local x)]_)_)_=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3/\x=strlit "a") |_,_=>false end.
Definition Yegd stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) (match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition Yege stage(p:prog 64):=match p with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=YegI(YegZ stage))&&negb(existsb(fun k=>YegJ k p)(Yegb stage)) |_=>false end.
Example stage_origins stage:let entry:=Yegc stage in let name:=YegI(YegZ stage)in forallb(Yrh entry(fun f=>bool_decide(f=name)))(functions guestAst)=true/\ forallb(YaG(Yij entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaG(Yege stage)(Yegd stage))(functions guestAst)=true/\ excludes_site(Yege stage)(Yegd stage)(Yega stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:YeI(YegJ k)QG.entry_call=[YegL k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem Yegf {F} stage(start r u:state 64 F):code start=Yi ->reached QG.entry_call start(Yega stage)r ->reached(Yega stage)r(YegV(YegZ stage))u ->exists k t args ls rt,List.In k(Yegb stage) /\reached(Yega stage)r(YegL k)t/\ YN(YegL k)(YegI k)args/\QJ.entry_call t(YegI k)args(YegV k)ls rt/\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(YJ _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D&Parents&Closed&Safe).
destruct(Ygd(Yegc stage)(fun _=>false)(fun f=>bool_decide(f=YegI(YegZ stage)))D Parents(Yega stage)r u(YegV(YegZ stage))Cr ltac:(destruct stage;reflexivity)ltac:(destruct stage;reflexivity)R ltac:(destruct stage;reflexivity))as(p&t&At&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(YaS _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>YegJ k p)(Yegb stage)=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[Yege]in Good;assert(E:bool_decide(YegI(YegZ stage)=YegI(YegZ stage))=true)by(apply bool_decide_spec;reflexivity);rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k&K&Tag).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Root At)Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[Yegb YegZ]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qb1h.
Module Qb1i.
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
Import QG QJ Qaf QN QT Qad QU QEX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qd4 Qdn Qc4 QG QV3 QH8 QY QIm Qb1e QoA Qb1g Qb1h Qaa.
Definition Yegg {F}(s:state 64 F)key low size:=exists b,Ya s key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Lemma Yegh {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s YbIj u ->Yegg u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(Yegf public_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(YegN start s st low C Root Floor Site)as(b&Hb&Lo&Hi).
pose proof(YegY Y2n st args ls rt b(YJ _ _(YJ _ _ C _ _ Root)_ _ Site)Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite Yo by(pose proof(w2n_lt Yy);lia);lia].
Qed.
Lemma Yegi {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s Y45 u ->Yegg u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(Yegf curve_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(YegO public_curve start s st C Root Site)as(pk&P&Same).
destruct(Yegh start s pk low C Root Floor P)as(b&Hb&Lo&Hi).
assert(H:Ya st(source_slot public_curve)b)by(unfold Ya;rewrite Same;exact Hb).
exists b;split;[exact(YegY public_curve st args ls rt b(YJ _ _(YJ _ _ C _ _ Root)_ _ Site)H Call Ent)|auto].
Qed.
Theorem Yegj {F}(start s en u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCy s ->Yj9(Ylb low)s ->reached YCy s Y45 en ->reached Y45 en YdN4 u ->Yegg u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(Yegf emitter_stage start en u C Full At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(YegO k start s st C Root Caller)as(orig&O&Same).
destruct K as[<-|[<-|[]]];destruct(Yegi start s orig low C Root Floor O)as(b&Hb&Lo&Hi).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(YegY emit_x st args ls rt b(YJ _ _(YJ _ _ C _ _ Full)_ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(YegY emit_y st args ls rt b(YJ _ _(YJ _ _ C _ _ Full)_ _ Site)H Call Ent)|rewrite Yo by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End Qb1i.
Module Qb1j.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT Qb1b QH8 Qb1c Qel Qdn Qd4 Qb1d QQ Qeg Qayk Qac Qb1P Qaf QJ QJa Qb1i QEX QoA QY QV3 Qb1R QG Qdl Qae QxT Qad.
Open Scope N_scope.
Theorem Yegk {F}(start s pk:state 64 F)hp a ws:mapped start ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yh2=Some(ValWord ws)) ->reached YCy s YbIj pk ->Yeez pk a.
Proof.
intros Map Seen Heap(Below&Limit)Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start YCy s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(YJ _ _(proj1 Map)_ _ Call)as Code.
assert(Floor:Yj9(Ylb(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s Y45 en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(YeRb en t a rv(path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeSa start v z ws a res Map(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _(reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt Yy)as Fit.
split;[|split;[|split]];intros e E.
+destruct(YegF start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(Yeg7 true start s e(w2n a+8)(proj1 Map)Call Floor Path)as(dst&Out&Low&High).
destruct(YpF(Yeg4 true)YCy s e mul2(w2n a+8)multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))as(cap&Ptr&Gap&Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+destruct(Yeg7 false start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+destruct(Yegj start s en e(w2n a+8)(proj1 Map)Call Floor Curve E)as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qb1j.
Module Q5L.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU Qel Qan Qb1Y Qcm QQ Qac Qai Qb1P QJ QEX Qb1j QY Qb1N QV3 Qb1R Qb1Q QG Qae QxT Qad.
Open Scope N_scope.
Theorem Yegl {F}(start s t:state 64 F)lower hp sender a ws:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCy,s)=(None,t) ->lower<=clock t ->Ya s(strlit "sender")sender ->Yn s hp ->w2n sender+20<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yh2=Some(ValWord ws)) ->Yn t hp/\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap(Room&Limit)Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(Yef5 s t sender(proj1 Ms)Sender Run)as(en&last&rv&tx&cid&At&Body&Tx&Id&Out&EnterG&EnterM&ExitM&ExitG).
pose proof(Yeer start s Map Base Seen)as Layout.
assert(EnLayout:Yb5 en Yc2 Yc1 YG).
{ unfold Yb5 in*;rewrite EnterG;exact Layout. }
assert(EnHeap:Yn en hp)by(unfold Yn;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n Yy)by lia.
assert(Regions:forall pk,reached YbIi en YbIj pk ->Yeex pk a/\Yeey pk a/\Yeez pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+exact(Yef7 start s t pk lower hp a Map Base Releases Saved Seen Run Time Heap(proj1 Older)Limit Public).
+split.
*exact(Yefm start s pk hp a Map Base Seen Heap Older Above Public).
*exact(Yegk start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(Yef1 en last tx cid hp sender _ _ _ a rv(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast&Cell).
split.
- unfold Yn;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Q5L.
Module Q7M.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag Qel QaV Qa8 QcV Qbg Qdh Qaf QJ QIA QY QN QG QxT.
Open Scope N_scope.
Local Example sender_after_state_init:forallb(cut_entry Yd7 YeRw YOC)(functions guestAst)=true/\ Yft Yd7 YeRw YOC QG.entry_call=true/\ Yft Yd7 YeRw YOC sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yegm input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sender_body s ->exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs/\ forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yh2=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed&Scan&Target).
destruct(Yfz _ _ _ Closed _ _ _ _ Code Scan Target At)as(q&st&Marker&Visit&Tail).
pose proof(Yc3 Yd7 _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycql input ctxt s0 k st D Visit)as(bs&ws&Block&Workspace&Floor).
pose proof(YJ _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ st _ s Ct(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(Yaj _ _ workspace_table_checked YeB st p v Ct eq_refl(reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Q7M.
Module Q5M.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QvU Qeo Qdr QeW QfN QQ QN QJ Qae QbM QbC QaT Qau Qar Qat Qck Qab Qad QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qks Qeh Qaud Qie QbW Qju.
Import Qvc Qok Qa7.
Lemma Yegn {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:let builder:=BuilderKeyBuffer buf in mapped en ->Ya2 en bs pl rows n bo arr tx log builder ->YcV en hp directory segments records zones ->Ymj en hp bs pl rows n bo arr tx log builder segments records zones ->Yrm en bs pl rows n bo arr tx log builder buf segments records zones ->YwS directory records zones floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->YcV last top directory segments records zones/\ Ymj last top bs pl rows n bo arr tx log builder segments records zones/\ Yrm last bs pl rows n bo arr tx log builder buf segments records zones/\ forall b len,YeE en hp directory segments records zones b len ->forall a,YA b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0&_&_&H&_&_&BsTx&TxEnd&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,YeE en hp directory segments records zones b len ->forall a,YA b len a ->memory last a=memory en a).
{ intros b len Piece a[Lo Hi].
pose proof(Yvq en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(YnP en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(Yp0 en last hp top directory segments segments records zones Dir M Dom Byte Top(proj1 Span)(or_introl eq_refl) (Names _(or_intror(or_intror(or_introl eq_refl))))Pieces).
- split.
+refine(proj1(YeBE en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones Snap(Y5a _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
*split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
*split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
*intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Ydn en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybz;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YA in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
+split.
*exact(YeCc en last bs pl rows n bo arr tx log builder hp top buf segments records zones Group(proj1 Dir)Top A Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ix).
*exact Pieces.
Qed.
Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:let builder:=BuilderKeyBuffer buf in mapped en ->Ya2 en bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yegn en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&_).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj(N.le_trans _ _ _ Bound(proj1 Span))Regions))))).
Qed.
Lemma Yego {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:let builder:=BuilderKeyBuffer buf in mapped en ->Ya2 en bs pl rows n bo arr tx log builder ->Ygy en bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->Ygy last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yegn en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeD3 en last h top directory seg seg rec zones ceiling index Dir Reads Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 en last h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydn en h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia.
Qed.
End Q5M.
Module Q6u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QiY QfT Qcj Qas Qai QG QJ QQ Qav Qae Qad.
Open Scope N_scope.
Local Opaque Yi.
Import QxT.
Definition Yegp(p:prog 64):=match p with|DecCall k One f[Const w]_=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24) |_=>false end.
Local Example sender_alloc_closed:forallb(YaG Yegp YmP)(functions guestAst)=true/\ forallb(YaG Yegp YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yegq {F}(start alloc:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YD6 alloc ->lower<=clock alloc ->Yn alloc hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C&I).
assert(A:Y7 alloc).
{ refine(Yld Yegp start alloc YD6 lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
End Q6u.
Module QTL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qar Qat Qck Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJh Q5L Q7M QxT QV3 Qa2 ProtectedGlobal Qaw Q5M QbW QhN Qbj Qct QT.
Definition Ynn(extra:word 64->N->Prop) (key:word 64)b len:=extra b len \/(b=key/\ len=24).
Lemma Yegr extra key:aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(Ynn extra key)key.
Proof.
intros Al Fit;split;[lia|intros a(j&J& ->);exists key,24;split;[right;auto|]].
unfold YA;rewrite(Yov key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YCy=true/\ globals_check(Yaf false)(preserves_key(Yaf false)24)YCy=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example sender_globals:globals_check(strlit "bs")(preserves_key(strlit "bs")24)YCy=true/\ globals_check(strlit "ts")(preserves_key(strlit "ts")24)YCy=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCy,s)=(None,t) ->lower<=clock t ->reached QG.entry_call start YD6 alloc ->Yn alloc key ->Yn s hp ->Ya s(strlit "sender")key ->aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yy ->memory s=memory alloc ->globals s=globals alloc|+ (strlit "heap_ptr",ValWord hp) ->forall bs pl rows n bo arr tx log buf extra,w2n YG<=w2n bs ->YcH bs pl rows n bo arr tx log buf extra alloc ->query_owned(Ynn extra key)key/\ YcH bs pl rows n bo arr tx log buf(Ynn extra key)t/\ w2n bs+80<=w2n key/\ (forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\ forall cell directory floor,w2n bs<=floor ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space&Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group&_).
pose proof Group as(h&old&fresh&Ptr&_&_&BsTx&TxKey&Bs&Ts&_).
unfold Yn in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(Yegm input ctxt s0 k s D At)as(bs' &ws&Name&Low&Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yn t hp/\memory t a=memory alloc a).
{ intros a L E;destruct(Yegl start s t lower hp key a ws M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End&W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];first[rewrite(globals_check_sound _ _(YbL _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbL _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbL _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbL _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:Ya2 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yd2z alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))). }
split;[exact(Yegr extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(Yeem alloc t bs pl rows n bo arr tx log buf extra(Ynn extra key)key hp Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YG)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End QTL.
Module Q6X.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec Qof.
Import alignment.
Import QaN Qdu Qhi Qagc Qol Qbp Qa4 QgU QbJ.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Import Qb1J.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma Yegs a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma Yegt k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->mark(DecCall k sh f args b)=false ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\ caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma Yegu a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b/\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Q6X.
Module Q5u.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaN QbE Qav QN QT QWH Qbo.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya4 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaS mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaS mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaS mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaS mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Q5u.
Module Q8Q.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QbG Qhi Qgq Qaec Qof.
Import alignment.
Import Qav QAY QgU QaN Qdu Qak Qkg Qhi QST QbJ Qagc QTs QDy Qdt Qa6A Q5u.
Definition Yegv high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:forallb(YaG YPR Yyy)(functions guestAst)=true/\ checked_binding_spine YPR Yyy Yag=true/\ incoming_slot YPR(strlit "index")Yag=true/\ forall high,incoming_slot(YdTA(Yegv high))(strlit "index")Yb3=true.
Proof. repeat split;try(vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma Yegw {F} high(s u:state 64 F):code s=Yi ->reached Yb3 s(Store(YRM high)(YW1 high))u ->FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=Yegv high).
assert(K:YdT9 k(Store(YRM high)(YW1 high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin&Closed&Check&_).
destruct(YdJH _ _ _ _ _ Origin C At K)as(p&x&Parent&Edge&Seen).
pose proof(YV2 _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(YazQ _ _ _ _ _ _ Way(proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn[YdTA]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Q8Q.
Module Q27.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QaV QJd QG QPM QL0 Qnv.
Example receipt_allocation_unique_check:forallb(YaG YdVK YZQ)(functions guestAst)=true/\ YeI(fun p=>negb(separated YdVK YZQ p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yegx {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start Yub s ->reached QG.entry_call start Yub t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed&Static).
exact(YdYw _ _ Closed QG.entry_call start Yub s t C Static eq_refl A B).
Qed.
End Q27.
Module Q78.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX Qnv QaX QbN QaR.
Open Scope N_scope.
Import QoC QbE Qagc Q5u Qnv QaXN.
Import extra.
Import Qb1J QbG Q27 QrJ Qrx.
Definition Yegy(high:bool):= [seq_second;seq_second;binding_tail]++(if high then[seq_second]else[]).
Definition Yegz(high:bool):=if high then Seq(Y01 true)Yt7 else YchG.
Example encoded_parent_checks:forall high,YqB(YeeS high)(Yegz high) /\ unique_route(Yegy high)(YLK[seq_first](YeeS high))Yag(Yegz high) /\ slot_route(strlit "index")(Yegy high)Yag=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.
Theorem Yeh0 {F} high(start u pub:state 64 F)count:mapped start ->reached QG.entry_call start Yub pub ->Ya pub(strlit "ntx")count ->reached QG.entry_call start(Y01 high)u ->exists j,Ya u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent&Route&Slot).
assert(On:YeeS high(Y01 high)=true)by(destruct high;reflexivity).
destruct(YkQ _ _ _ _ _ Parent(proj1 M)At On)as(x&Seen&Edge).
destruct(YeO _ _ _ _ start x Route(proj1 M)Seen)as(en&Entry&Path).
pose proof(YmY _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(Ycot start en M Entry)as(init&head&j&ls&rv&last&Visit&Past&Guard&Id&Cap&Rest).
destruct(Ycox start init M Visit)as(pub2&Pub2&_&Same).
pose proof(Yegx start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold Ya;rewrite Keep;exact Id|].
apply(Ycow start init head j count M Visit Past);[unfold Ya;rewrite Same;exact Count|exact Guard].
Qed.
End Q78.
Module Q7R.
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
Import QN QT QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QaN Qdu Qhi Qagc Qol Qbp Qa4 QgU QbJ.
Local Abbreviation body:=(before_mark YnH(Ydm false)).
Import Qb1J Qmh Q6X.
Lemma Yeh1 {F}(m enc:state 64 F):evaluate(YbDp,m)=(None,enc) ->memory enc=memory m/\ forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold YbDp in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as<-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Q7R.
Module QRv.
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
Import QaN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=if early p then Some p else if late p then None else match p with|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma Yeh2 p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn[first_before];rewrite H;reflexivity. Qed.
Theorem YwO {F} target(last:state 64 F)p s q:caller_path late target last p s ->first_before p=Some q ->exists u,caller_path early q u p s/\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn[first_before];intro Found.
- rewrite(Yeh2 target H)in Found;destruct(early target)eqn:Hit.
+injection Found as<-;eexists;split;apply at_mark;assumption.
+discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(mid&Left&Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+injection Found as<-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+rewrite H in Found;destruct(IHPath Found)as(st&Left&Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import QJ.
Lemma YRf {F} mark target(u s:state 64 F)key sh f args tail:mark(DecCall key sh f args tail)=false ->caller_path mark target u(DecCall key sh f args tail)s ->exists pc ls rt val z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let bound:=set_var key val(set_locals(locals s)z)in child_run(DecCall key sh f args tail)s tail bound/\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QRv.
Module Qb1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdr QqC QJ Qab QN QT Qad.
Open Scope N_scope.
Import QiG.
Import QbM Qa7 Qau QaT Qbh Qbk Q1R Qcy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qad.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qay QGB Qgd Qbh Qcy.
Lemma Yeh3 {F}(s:state 64 F)hp bs pl rows n bo arr dst:sourceBase<=w2n bs ->Ysy s bs ->w2n(YD bs)<=w2n dst ->YeeT s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start&End&Records)Bound log buf items Group Rows q In b len Seg[Lo Hi].
destruct(YclN s bs(YD bs)(block_rows++[YaJ])(Yac bs(n2w 80))ltac:(lia)YclL Records)as(initial&Bind&Ordered).
assert(Eq:items=initial).
{ apply(Yvp s hp(YD bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(YclP s _ _ _ item Ordered Member)as(stop&_&Max&Ready).
exact(YclD s stop _ item Ready Max). }
subst items;destruct(YclP s _ _ _ q Ordered In)as(stop&_&Max&Ready).
destruct(Ydn s stop q b len Ready Seg);lia.
Qed.
End Qb1k.
Module Qg2.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau QdZ Qnl QlP Qa7 Qar QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QDk Qbh QbM Qbk Qay QbJ.
Import Parameters.
Definition Ydk(bo req:word 64):=w2n req+128-w2n bo.
Definition YM1 owns(bo req b:word 64)(bytes:N):Prop:=owns b bytes \/(b=bo/\bytes=Ydk bo req).
Definition Yeh4(bo req:word 64)(items:list table_instance):=forall q,List.In q items ->forall b bytes,YV q b bytes ->YU bo(Ydk bo req)b bytes.
Lemma Yeh5 {F}(s:state 64 F)hp owns items bo req:Yd1 s hp owns items ->Yeh4 bo req items ->Yd1 s hp(YM1 owns bo req)items.
Proof.
intros(G&Peers)Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R&Apart);split;[exact R|].
intros base len b n[Old|[-> ->]]Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.
Import QaT Qog.
Lemma Yeh6 {F}(s:state 64 F)lo hi items bo req:ordered_instances s lo hi items ->w2n hi<=w2n bo \/ (w2n bo<=w2n req/\w2n req+128<=w2n lo) ->Yeh4 bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(YclP s hi items lo q Ordered In)as(stop&Min&Max&Ready).
destruct(Ydn s stop q b len Ready Seg).
unfold YU,Ydk;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.
Lemma Yeh7 bo req old fresh:Yeh4 bo req old ->Yeh4 bo req fresh ->Yeh4 bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End Qg2.
Module QSG.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 QcJ QbC Qa0 Qbh Qde QaT Qbk QJ Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFr Qg2.
Definition YHD {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=forall hp old fresh,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp(YdC(Ybz bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Yeh4 bo arr(old++fresh).
End QSG.
Module Q79.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qeo Qdr QeW QQ QN QJ Qae Qbh QbA Qcy Qde QbC Qa0 QaT QcJ Qbk QdC Qau Qar Qat Qck Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qks.
Import QSG Qg2 Qog Qa7.
Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya2 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YHD s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Ya2 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ YHD t bs pl rows n bo arr tx log builder/\ forall extra,YcH bs pl rows n bo arr tx log buf extra s ->YcH bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
set(owns:=YdC(Ybz bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:Yn t hp)by(unfold Yn;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Gr':Yd1 t hp owns(old++fresh)).
{ apply(YxZ s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a I Seg[Lo End];pose proof(Sep r I b len Seg).
unfold YU,Ydk in*;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(YaU t bs)(block_rows++[YaJ])os ->List.Forall2(YaU t tx)tx_rows fs ->Yd1 t top owns(os++fs) ->old=os/\fresh=fs).
{ intros top os fs B T G;exact(YqQ t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:Ya2 t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra(_&Size&Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold Yn in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh(proj1 Dir)Bl Tr Gr). }
exists hp,parts,records,zones;split.
+refine(Yp0 s t hp hp directory parts parts records zones Dir M Dom Byte Top(N.le_refl _)(or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_).
intros b len Piece a[Lo End];pose proof(Yvq s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);apply Keep;lia.
+split.
*destruct Snap as(os&fs&B&T&G&OldSep).
destruct(YqQ s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
*split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold Yn in H;rewrite Top in H;injection H as<-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf3 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte _).
intros b len a Seg[Lo End];pose proof(YtS s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Q79.
Module Q8x.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW QQ QG QN QJ QY QaT Qau Qat Qck Qaa QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QxT Qbj QT.
Import Qrx Q6X QaN ProtectedGlobal Qak QD1.
Import Q79 QTa Q78 Q6J QrJ QSG QxW Qnv Qku.
Local Abbreviation mark:=(Yfu "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YchG st ->caller_path mark YD6 alloc YchG st ->reached QG.entry_call start Yub pub ->Ya pub(strlit "ntx")count ->w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yj st bo 24=Word txs ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->YHD st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ya2 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->Ya2 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\ forall extra,YcH bs pl rows n bo arr tx log buf extra st ->YcH bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change YchG with(Seq(Y01 false)(Seq(Y01 true)Yt7))in Path.
destruct(Yegs _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(Yegs _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(Y01 false)st)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yeh0 false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeRu start st M B At))as(bytes&len&Enc).
assert(L:w2n(Yn3 txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(YAB txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(H:w2n(Yn3 txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(YAB txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Yn3 txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(YchL st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start Yt7 v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y9a _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ AtA),<-(Qbj.reached_byte_order _ _ _ _ AtV);exact Bv)Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Q8x.
Module Q8y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 Qdr QeW Qai QQ QG QN QJ Qae QaT Qau Qat Qck Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJh QxT QT.
Import Q6k Qrx Q7R Q6X QRv QaN Qmh Qol Qas QbW Qwl ProtectedGlobal Qa2 Qak QD1.
Local Abbreviation body:=(Ydm false).
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Definition Yeh8:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)Yeh8=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body m ->lower<=clock m ->caller_path mark YD6 alloc body m ->exists st,caller_path mark YD6 alloc YchG st/\ reached QG.entry_call start YchG st/\ mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\ forall hp,Yn m hp -> (forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\ forall bs pl rows n bo arr tx log buf cell directory floor,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->Ya2 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\ forall extra,YcH bs pl rows n bo arr tx log buf extra m ->YcH bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbDp YbDq)in Path.
destruct(Yegs _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change YbDq with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction") [Var Local(strlit "tx")]YchG)in Tail.
destruct(YRf mark YD6 alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]YchG eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YI _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key Yeh8 ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbP key _(YbL key 24)encoder(All key In) (set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(Yeh1 m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YI _ _ _ _ Run Me)|split;[apply Names;cbn[Yeh8 List.In];tauto|]].
intros hp Hp.
destruct(YeXr start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(Yeh1 m enc Index)as(Mem&Gl).
assert(Ae:YaH enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaH;rewrite !Gl by discriminate;auto. }
destruct(YchF(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)ltac:(intros key In;apply Names;cbn[Yeh8 List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(Y1N m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Q8y.
Module Qb1l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qb2 Qai5 QJ QN QT Qab Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4 QaoM QdV QcR QaoK.
Theorem Yeh9 input ctxt s0 k b sys lower ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n ws/\ w2n ws+8<=w2n bs/\ exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\ w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(YdsY input ctxt s0 k sys lower D Sys Cut U P)as(first&hp&owner&lo&hi&base&row&Site&_&_&Layout&Order).
pose proof(Yfl start b first(evaluate_decls_functions _ guestAst s0 D)B Site)as<-.
destruct Layout as(_&_&Front&Earlier&_&W&Registered&G&_).
rewrite Ws in W;injection W as<-. rewrite Bs in G;injection G as<-.
destruct Registered as(_&_&_&Scratch&_).
split;[lia|split;[exact(proj1 Order)|]].
destruct(YdsV input ctxt s0 k sys lower D Sys Cut U P)as(b0&hp0&ws0&bs0&bo&item&Site0&Path&H&Limit&Bs0&Older&Work&Cache&Rest).
destruct Work as(_&_&_&nib&Nib&_).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qb1l.
Module Qb1m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG Qgo QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZA.
Import SourceSemantics.
Import QaXB QcG Qan Qae Qad Qfh QhG QaXD Qaa QafT QaVC QaVD.
Theorem YehA input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyb h ->exists hdr si pl arr n,Yn h hdr/\w2n hdr<=w2n Yy/\Ycz h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yod h arr hdr n/\QaVC.Ycha h arr n pl/\ w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr/\YxY start hdr(pl+n2w 32)%w/\w2n YG<=w2n si/\YxY start hdr si/\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycnz input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) & (Size&arr&n&Arr&Num&Bound&Order&Fits& [Raw Ranges]) &Witness).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqe st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|split].
+apply(Yco9 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+split;[unfold QaVC.Ycha;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
*right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;rewrite Yo by(pose proof(w2n_lt hdr);lia);lia.
*split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia|exact Order]].
Qed.
End Qb1m.
Module Qb1n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QcG Qec Qan Qai QgU QaN QhG Qfh QaZ0 QaZ9 QaVC QgJ.
Theorem YehB input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygh en ->Yn en hdr ->w2n hdr<=w2n Yy ->Ycz en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\YxY start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->Ycha en arr n pl ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->Ycha fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yo;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=Ypl arr j)by(unfold Ypl,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor&O).
assert(Ord:YxY start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(YcwR input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V(conj P(eq_ind_r(fun a=>memory en a=Word len)L Len))ltac:(lia)ltac:(lia)Ord Prior Saved Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qb1n.
Module Qb1o.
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
Import QN QT QU Qaa QaN QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv QZ Qaf Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qw4 Qah Qbo QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaVD QaVK Qbg QaVp QaVt QaVs QaWB QaWC QaWD Qa8 QaNK QaWV QaXB QaYu QaVC QafT QaZA.
Theorem YehC input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB u ->exists si pl bs,Ya u(strlit "si")si/\memory u si=Word pl/\Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\YaK(w2n bs)(globals u) /\YLp u pl bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd7 YeB=true)by reflexivity.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yci3 HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YckO input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YckQ b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yse v(w2n fin)Yc2 Yc1 out)by(unfold Yse;change(Yse b(w2n fin)Yc2 Yc1 out);unfold Yse;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YckS v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycl4 h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
destruct(Ycl5 db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycvy z u _ Mz Fz Rz)as(bs&Block&Before).
destruct(Ycl6 z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycl7 last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(Ycnz input ctxt s0 k u D Path)as(_&_&_&_&_&_&_&_&_&_&_&_&_&lo' &ws' &other&_&H&A&_).
rewrite Block in H;injection H as<-;exact A.
- apply(Y0A b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl&rows&cnt&P&C&B&G&Top& [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qgo QaX QaZA QafT.
Theorem YehD input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyb h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YaK(w2n bs)(globals h) /\YLp h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(YehC input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YJ _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(Y0A st h payload bs bs Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb1o.
Module Qb1p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdh Qgo Qec Qac Qan Qai QgU QaN QaZ0 QaZ9 QaVC Qcr.
Import extra.
Import Qb1m Qb1n QaVC.
Local Lemma YehE {F}(s:state 64 F)f body params sh pc rt p:code s=Yi ->FLOOKUP Yi f=Some([(strlit "si",One)],(body,sh)) ->lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->Ya(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate]. Qed.
Import Qb1o Qgb Qag.
Theorem YehF input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yyb h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Ygh bindings rt ->let en:=set_locals bindings(dec_clock h)in evaluate(Ygh,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\YaK(w2n hdr)(globals fin) /\YLp fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ygh en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YehA input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(YehE h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(YehD input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yap _ _(proj1 Qgb.block_pointer_after_init)(Ygh,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YcwR input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- split;[eapply YcoX;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply Yo;pose proof(w2n_lt hdr);lia).
destruct(YcwR input ctxt s0 k _ fin hdr si pl arr n ret lower(pl+n2w 32)%w arr(n2w n)D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Arr(eq_ind_r(fun a=>memory h a=Word(n2w n))Count Off))ltac:(lia)ltac:(lia)PlOrder Prior Saved Run Time)as(P&L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(YehB input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qb1p.
Module Qb1q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QbE QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qgo Qec Qac Qak Qan Qai QgU QaN QaZ0 QaVC.
Import extra.
Import QaVC Qb1p Qg7 QaXe QaX QbE.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]Ycq8 Yyb YpZ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YehG input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YpZ site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\YaK(w2n hdr)(globals site) /\YLp site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeO _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(YlU[seq_second]Ycq8 _ _ _ _ _ YpZ h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(YehF input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qb1q.
Module Qb1r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QbE QaP QaS Qad Qcz QeA QaN Qaj QaX QU Qdc Qa2 QaY Q8I QaXd Qcm QaXc QhP Qac.
Import extra.
Import QnJ ProtectedGlobal Qan Qg7 QaXe Qai QBf QaJ.
Import Qah Qaw Qb1q QaVC Qgb Qag.
Theorem YehH input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yr3 t ->Y7 t/\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaK(w2n hdr)(globals t) /\YLp t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(YeO _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached YpZ s Yr3 t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YehG input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)At)as(si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Ptr&Low&Cap) &Rows).
destruct(YcqB start s lower M Base Prior Saved At ltac:(pose proof(Yay _ _ _ _ To);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(YcqA start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(YmY _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(YlU[seq_second;binding_tail;seq_second;seq_second]Ycq5 _ _ _ _ _ Yr3 s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAp _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b Yc2 Yc1 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbL(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.YbL(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycq2 b u(loc "hdr")(loc "bh")next fp sp Yc2 Yc1 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycq5 Ycq4 Yr3)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(Ygj _ Ycpw _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaH;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)YpZ _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(Y0A s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1r.
Module Qb1s.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QbE QaP QaD QaN QaX QU Q8I.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QaZA Qaf QafT QaYv QgC QaXB Qb1q Qg7.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeO _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (YmY _ _ _ _ _ _ _ U Frame(YJ _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem YehI input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yno s ->Ya s(strlit "si")si ->Yh6 start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeO _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(Yco1 input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(Ycvz input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
End Qb1s.
Module Qb1t.
Import Qan QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QbE QaP QaS QaD Qcz QeA QaN Qaj QcY QaX QU Q8I QaXc Qac.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah Qb1r QaVC.
Import SourceSemantics.
Import Qgb Qag.
Theorem YehJ input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Yno s ->Y7 s/\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory s si=Word pl/\YaK(w2n hdr)(globals s) /\YLp s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached Yr3 b Yno s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(YehH input ctxt s0 k b lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)V)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Hp&Low&High) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(YmY _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(YlU[seq_second;seq_second;seq_second] (YkW "validate_header")_ _ _ _ _ Yno b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycpp entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycpx entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkW "validate_header")Ycq1 Yno)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygj no_reads YhD _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaH;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)Yr3 _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(Y0A b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qb1t.
Module Qd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP QaD QaN QaX QU Q8I.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QaZA Qb1q Qg7 Qb1s Qb0 QdV QcR.
Definition Ybc {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem YehK input ctxt s0 k s si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yno s ->Ya s(strlit "si")si ->w2n si+96<=w2n pl ->Ybc start pl.
Proof.
intros D start Root S Gap.
pose proof(YehI input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _(proj1(proj2 count_validation_path))C Root)as(v&V&_).
destruct(YeO _ _ _ _ _ _(proj1 allocated_hash_route)C V)as(a&A&_).
destruct(YeO _ _ _ _ _ _ header_hash_binding_route C A)as(h&H&_).
destruct(YeO _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&At&_).
destruct(Y7F input ctxt s0 k st D At)as(hp&ws&bs&item&_&_&_&_&_& (_&_& (digits&Hp&_) &_) &_&Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qd2.
Module Qb1u.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaS QaD QaN QaX QU Q8I Qac.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah QaVC.
Import SourceSemantics.
Import Qdk Qb1s Qb1t QiD QaZD QaY6 Qia Qlh Qaw Qd2 Qgb Qag.
Theorem YehL input ctxt s0 k out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->reached QG.entry_call start Yox out ->exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory out si=Word pl/\YaK(w2n hdr)(globals out) /\YLp out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&q&t& [= <-] &Edge&_& <-).
assert(Next:reached Yno s Yox t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(YehJ input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ Next);lia)Visit)as((hp&fp&sp&P&O) &si&pl&hdr&Block&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycwa start s Yno M(Yab _ _ _ D) (YG6 _ _ D)eq_refl Visit)as(ws&HpW&W).
pose proof(YehI input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycqt start s M(Yab _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YIN,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxF,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxF en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(Ykw _ _ _ _ Normal)]]. }
pose proof(Ycsq start en ws M At W)as Writes.
destruct(Ycqp en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)Yno _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(YehK input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(Y0A s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1u.
Module Qb1v.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qby QbE QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan QaJ QaD Qiy QhV QhW Qbp Qcz QeA Qby Qdd Qc8 Qb1u QaVC Qd2 Qgb Qag.
Theorem YehM input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yzg t ->exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaK(w2n hdr)(globals t) /\YLp t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(s&Site&Path).
pose proof(YdG _ _ _ _ _ Path)as At.
destruct(YehL input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ At);lia)Site)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycsu start s lower M(Yab _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ At);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y4N)Yox s Yzg t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y4N(YkW "execute_block")Yaul Yzg)by(exact(proj2(proj2 U))).
rewrite(YmY _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yauj _ _ _ _ _ Alloc);reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycp8 s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)Yox _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yql _(Ytj _)_(YbJE _) (before_mark(YkW "execute_block")Yox)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+apply(Y0A s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1v.
Module Qb1w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QcB Qav QbX Qc7 Qdc QaD QaS QaJ QaXP QhV Qb1v QaVC QaX Qai Qan Qah.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yi5 en ->exists u,reached QG.entry_call start YoY u/\ clock en<=clock u/\globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygd Ycp9 Ymm YcpA Decl Parents QG.entry_call start en Yi5(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaS YcpB(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(YcpC p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[apply(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi5,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Import Qd2.
Theorem YehN input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock en ->reached QG.entry_call start Yi5 en ->exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory en si=Word pl/\YaK(w2n hdr)(globals en) /\YLp en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c&Call&Time&G&Mem&_&S).
destruct(YeO _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YehM input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(Y0A c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb1w.
Module Qb1x.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaS Qb7 Qec Qc8 QaXQ QaN QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai QaVC.
Import SourceSemantics.
Import Qbc Qb1w QaXQ Qd2.
Theorem YehO input ctxt s0 k out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->reached QG.entry_call start Yas out ->exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya out(strlit "pl")pl/\Ya out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr/\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\YaK(w2n hdr)(globals out) /\YLp out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _(proj1 count_read_path)C Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi5 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(YehN input ctxt s0 k en lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
pose proof Rows as(_&arr&n&A&Count&Bound&More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhi _ _ _ V)as(w& ->);destruct(YMu en(strlit "si")0 w V)as(p&P&W);unfold Ya in P;rewrite Si in P;injection P as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yhi _ _ _ V)as(w& ->);destruct(YMu _(strlit "pl")40 w V)as(p&P&W);unfold Ya in P;cbn[locals set_var set_locals]in P;rewrite FLOOKUP_UPDATE in P;injection P as<-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as<- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qb1x.
Module Qb1y.
Import Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qaz Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QPj QaP QaS Qaa Qad Qb7 Qc8 QaN QaX QU Qac.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah QaVC.
Import SourceSemantics.
Import Qb1x QPj Qcj Qai QBf Qsu QaXO QaZH Qaw.
Definition YehP:=YLK[binding_tail;seq_second]Ycoz.
Example cleared_output_route:unique_route[seq_second;seq_second]YehP Yas YsF.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qd2 Qgb Qag.
Theorem YehQ input ctxt s0 k last lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->reached QG.entry_call start YsF last ->exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya last(strlit "pl")pl/\Ya last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals last) /\YLp last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeO _ _ _ _ _ _ cleared_output_route(proj1 M)Root)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&_& <-).
assert(Path:reached Yas s YsF b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _ Path);lia).
destruct(YehO input ctxt s0 k s lower D Prior Saved Time Begin)as(pl&hdr&arr&n&Block&Nibble&PlLow&Pl&Ntx&Arr&Count&Bound& (old&Ptr&Low&High) &Rows).
assert(A:Y7 s).
{ refine(Yld Yig start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M(Yab _ _ _ D)Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo&fp&sp&P&O);rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtA,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yqt,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YI _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(Ycoy a b bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yac bo(n2w 88)));lia)Clear)).
destruct(Ycwm s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' &_&Keep).
assert(Loc:locals b=locals a)by(destruct(YbM _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)Yas _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Pl';exact Pl|split;[unfold Ya;rewrite Loc,(Yauj _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+exists(Yac bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+apply(Y0A s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1y.
Module Qb1z.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qam QN QT QQ QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import Qdt QbE QaP QaS Qaa Qb7 QaD QaZ QaN QaX.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QBf Qsu Qiu QaY7 QaP Qhw QaM Qdx.
Definition YehR:=spine_route(YkW "bal_init")YsF.
Example reflected_builder_route:unique_route YehR(YkW "bal_init")YsF YvR.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YehS ds p:=forall F(s t:state 64 F)bo frame,unique_route ds(YkW "bal_init")p YvR ->follows_route ds p s YvR t ->mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals t) /\holds frame(memory t).
Local Lemma YehT ds q off value:q<>Store(YfK(strlit "bo")off)value ->off<88 ->YehS ds q ->YehS(seq_second::ds)(Seq(Store(YfK(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
assert(W:evaluate(Store(YfK(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(Ybl _ _ _ _ W)as(_&G).
apply(IH F a t bo frame(proj2 U)Path(YI _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below).
apply(YbBn frame bo(memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(YsW s a(YfK(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo;destruct Floor as(h&_&Hi&_);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma YehU ds q key sh args k:YehS ds q ->YehS(binding_tail::ds)(DecCall key sh(YO0 k)args q).
Proof.
intros IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
destruct(YlU ds(YkW "bal_init")_ _ _ _ _ YvR _ _ U(proj1 M)E)as(pc&ls&rt&rv&mid&Call&Run& ->).
destruct(Ycsy k _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor ltac:(intros x H;specialize(Below x H);lia)Held Run)as(Floor' &Held').
pose proof(Yct0 k _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(YI _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem YehV:YehS YehR YsF.
Proof.
assert(Stop:YehS[]YvR)by(intros F s t bo frame _(_& <-)_ B G _ H;auto).
repeat first[exact Stop|apply YehT;[discriminate|vm_compute;reflexivity|]|apply(YehU _ _ _ _ _ BlockAllocate)|apply(YehU _ _ _ _ _ BlockList)].
Qed.
End Qb1z.
Module QAy.
Import Qan QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qaz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QbE QaP QaS Qaa Qb7 QaN QaX QU Qac.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah QaVC.
Import SourceSemantics.
Import Qai QBf Qsu Qaw Qiu QaY7 QaP Qhw Qb1y Qb1z Qby QPM Qb2 Qf3 Qgs Qd2 Qgb Qag.
Theorem YehW input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YvR t ->exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals t) /\YLp t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(YeO _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YehQ input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia)Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
destruct(YehV _ s t bo(Ycsz(w2n hdr)(memory s))U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia)ltac:(intros addr H;reflexivity))as(Bt&Fl&Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)YsF _ _ _(proj1 Ms)eq_refl(YdG _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path);exact Pl|split].
- unfold Ya;rewrite(YmY _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(Y0A s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]YJz YvR YaO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YnR input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YaO site ->exists pl hdr(bo:word 64)n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ybc start pl/\w2n YG<=w2n pl/\Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n hdr+88<=dimword 64/\YLp site pl hdr/\YT3 site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeO _ _ _ _ _ _ first_beacon_builder_route(proj1 M)Root)as(s&Visit&q&b& [= <-] &E&q2&u& [= <-] &Sk&_& <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Path:reached YvR s YaO b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _ Path);lia).
destruct(YehW input ctxt s0 k s lower D Prior Saved Time Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YctH start s lower M(Yab _ _ _ D)Prior Saved Visit Time)as A.
assert(Run:evaluate(YOZ,s)=(None,b))by(inversion E;subst;assumption).
destruct(Ycwp s b(w2n bo+88)Ms A Cap Run)as(Builder&lo&End&Pl' &_&Keep).
assert(Loc:locals b=locals s)by(destruct(YbM _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yaj _ _(proj1 Qgb.block_pointer_after_init)YvR _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)YvR _ _ _(proj1 Ms)eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp&_&Floor&_);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(Y0A s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QAy.
Module Qb20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qam Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeS QaX QaY7 Qhw Qid Qiu Qma QaH QhZ Qb2 Qev QaT Qam Qbc QiZ QaM QaP.
Definition YehX {F}(s t:state 64 F)key(bo:word 64)limit:= (forall j w,key<>j ->Ya s j w ->Ya t j w) /\ (forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).
Lemma YehY {F} k key args pc ls sh(s fin t:state 64 F)value bo limit fields off:let st:=set_var key(ValWord value)(set_locals(locals s)fin)in mapped s ->Ypa s bo limit fields ->off+8<=88 ->QJ.entry_call s(YO0 k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->evaluate(Store(YfK(strlit "bo")off)(Var Local key),st)=(None,t) ->YehX s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo&Fit&Floor&Fields).
destruct(Ycsy k s fin args pc ls sh(ValWord value)limit(Ycsz limit(memory s))M Entry Floor ltac:(auto)ltac:(intros a W;reflexivity)Run)as(_&Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(Yct0 k _ _ _ _ _ _ _(proj1 M)Entry Run)by auto;exact Bo. }
destruct(YbS st t _(Var Local key)_ value(YdJ _ _ _ _ G)ltac:(apply YaT)Store)as(_&_&Other).
split.
- intros j w Ne H;unfold Ya;rewrite(proj1(Ybl _ _ _ _ Store)).
apply(Yat _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qb20.
