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
Module QRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad.
Import QbD Qaq.
Import Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QnA Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq Qit QaE Qad Qbb QbL Qbc Qaj QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QQ QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz QAJ QSU Qdu Qbc QbD Qaj Qcs Qbs.
  Definition finish_names:=QOP.finish_names.
Definition finish_allow:=QOP.finish_allow.
Definition base_leaf:=QOP.base_leaf.
Definition ev_store:=QOP.ev_store.
Definition handler_leaf:=QOP.handler_leaf.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 Yi guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma Yebh(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(YebY x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->YN site f args ->YcR root start P site f args.
  Hypothesis placed:forall de dv(s:state 64 F)dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n Yy ->misses_words y dst(flatten v).
  End FinishChild.
End QRU.
Module QIv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfP SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL Qbc QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz Qng QAJ QSU Q7X QU0 QRU QfP.
Local Opaque Yi guestAst evaluate.
Example restore_quiet:YeZ(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
  Import QcF Qdu Qbc.
Definition no_calls(_:funname):=false.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
  Import Qbs.
    Import ProtectedGlobal.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
          End QIv.
Module Qb0i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qad SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qi7.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition Yebi {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\ aligned 3 stop/\w2n hp<=w2n stop/\w2n stop<=w2n Yy.
  Import Qv8.
    End Qb0i.
Module Qb0j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfP SiteTracker Qbc Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QRU QAJ QfP QcF Qdu Qbc QQ QaE Qbs ProtectedGlobal Qv8.
Local Opaque Yi guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Example create_facts:YeZ(strlit "alloc")=true/\YeZ(strlit "memcpy")=true/\ FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
    End Create.
Local Opaque arithmetic_reader arithmetic_read_only Ye8 YoE.
          End Qb0j.
Module Qb0k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO Qw6 QE9 Qmx QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8.
Import QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 QSM QSo QaP QTq QSP QSI QSC QaT QTx QDO QOm Qu3 QTH QTI QjN QCF QRz.
Import QWB QKh QSf Qit FirstDirectRows Qb0h Qb0j QAJ Qazs QP6 Qau QcF Qdu QaE Qv8.
Local Opaque Yi guestAst evaluate.
    Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
    End Commit.
End Qb0k.
Module Qb0l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 Qit Qag QQ0 QQE.
Import QKh QDO Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM Qw6 QR8.
Local Opaque Yi guestAst evaluate.
  Import Qazs Qazr QSD Qau.
  Import QSn QAJ Qb0k Qb0h.
Example jdel_bs_keeps:forallb(Qag.entry_ok(strlit "bs")YeXj)(functions guestAst) &&Qag.keeps_key(strlit "bs")YeXj(Yh guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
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
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QaA QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qa0 QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 Qym QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit QaE Qad Qbb QbL QHU QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 QaA Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas QaE.
Open Scope N_scope.
Import QaA Qbb QCO.
Import QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker Qac.
Import Qab QeG Qcy QP6 QaK Qit QQ QaD QQ0 QQE QKX.
Import Qa0 QDO Qu3 QOm QaP QPq.
Import QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 QWB QSf QSM QKP Qw6 QR8 QHU Qazs Qazr QSD Qau QcN QSn QAJ Qb0k Qb0h Qb0l QKh QTq.
Local Opaque Yi guestAst evaluate.
  Lemma Yebj {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->exists f16 f24 f32 f48 f64,List.In f16 fresh/\List.In f24 fresh/\List.In f32 fresh/\List.In f48 fresh/\List.In f64 fresh/\ Yl s tx 16=Word(Yq f16) /\Yl s tx 24=Word(Yq f24) /\Yl s tx 32=Word(Yq f32) /\ Yl s tx 48=Word(Yq f48) /\Yl s tx 64=Word(Yq f64) /\ List.NoDup[Yq f16;Yq f24;Yq f32;Yq f48;Yq f64].
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOH _ _ ND)as(ND1&_);destruct(YOH _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
  Lemma Yebk {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:Yg0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[16;24;32;48;64] ->Yl w tx off=Word(Yq r0) ->Ybi w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(Yebj w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&_).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]]; [rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];injection S as E;rewrite(Ya9 w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
  Theorem Yebl {F}(Q:state 64 F->Prop)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YuM s tx log ->mapped s ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n nj<YbO -> (exists top z fin,evaluate(YMW,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\ (forall outer,YaS s hp outer ->YlN s log(w2n nj)hp outer ->YlN z log(w2n nj+1)top outer) /\ Yyp s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\ code z=Yi/\Ya z(strlit "t")tab/\Ya z(strlit "key")key) -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) -> (forall(en u:state 64 F)v,w2n nj<YbO ->Yyp s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top&z&fin&Ev&Frame&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&Cz&Tz&Kz)QEq DelStep.
pose proof Rs as(hq&_&_&_&Hq&Al&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:Yam z bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeVF s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold YMW in Ev.
destruct(YaE(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1&A1&Rest).
destruct(YeXm z z1 nj Nz A1)as(Fz1&Lz1&Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m&Em&Er).
destruct(YbM _ _ z1 m None Em Logic.I)as(vs&p&ls&rt&v&u&Args&Lk&Run2&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold Ya in Tz,Kz;rewrite Tz,Kz in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite Cz1,Cz,YeXn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in*.
assert(FrEn:Yj en=Yj(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+YP<=w2n tx)by exact After.
assert(OHen:YuM en tx log).
{ refine(YeXi s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(Yj en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:Ya en(strlit "t")tab)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:Ya en(strlit "key")key)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(YeXo en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:Yyp s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,Yn en top0/\aligned 3 top0/\w2n hp<=w2n top0<=w2n Yy).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(Yj en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals Yj set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(YeWv _ _ _ _ Er)as(Mu&Gu&Du&Bu&_).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem Yebm {F}(Q:state 64 F->Prop)root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:mapped start ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuM s tx log ->Yn s hp ->aligned 3 hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s -> (forall(en u:state 64 F)v,w2n nj<YbO ->Yyp s en hp log ->memaddrs en=memaddrs s ->be en=be s -> (exists top,Yn en top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(YeXv root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)as[Same|(top&z&fin&Site&Ev&Frame&Ncap&Span&Alt&Hz&RetZ&Older&Dz&Bz&Gz&PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(Yebl Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold Ya in*;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import QSn QAJ Qb0k Qb0h Qazs Qazr QcN.
Lemma w2n_add_small(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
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
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QDO QOm Qu3 QTH QTI QjN QCF QRz Qazs Qazr QP6 Qat QcN Qv8 Qazt Qb0m QTx QWB QSD QAJ Qau Qajc Qfk.
Local Opaque Yi guestAst evaluate.
  Definition Yebn {F}(s:state 64 F)(tx:word 64):=forall hp,Yn s hp ->exists r,Yl s tx 24=Word(Yq r) /\YaS s hp r.
  Theorem marks_keep {F}(s t:state 64 F)tx hp stop:Yebn s tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<dimword 64 -> (forall a,YC tx 72 a ->memory t a=memory s a) -> (forall r b len a,Yl s tx 24=Word(Yq r) ->YaS s hp r ->YV r b len ->YC b len a ->memory t a=memory s a) ->Yebn t tx.
Proof.
intros Mr H Pt Le D B Fit Ktx Kr hq Hq.
pose proof(Ydf t stop hq Pt Hq)as Eq;subst hq.
destruct(Mr hp H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Ktx;[exact S|].
unfold YC;rewrite(w2n_add_small tx 24 ltac:(lia));lia.
- apply(YY9 t hp stop r);[|exact Le].
apply(YeU s t hp r Tr D B);intros b len cell Sg C;exact(Kr r b len cell S Tr Sg C).
Qed.
      End Qb0n.
Module QkJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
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
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qbl QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ Qbl.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw6 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab QaC Qcy.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QDO QOm Qu3 QTH QTI QjN QCF QRz Qazs Qazr QP6 Qat QeG QcN Qv8 QaK Qazt Qb0m QTx QWB QSD QAJ Qau Qajc Qfk Qb0n.
Local Opaque Yi guestAst evaluate.
  Definition Yky {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,Yn s hp ->exists r,Yl s base off=Word(Yq r) /\YaS s hp r.
Definition Yebo {F}(s:state 64 F)(bs tx msg:word 64):=Yky s bs 72/\Yky s tx 24/\Yky s msg 152/\Yky s msg 160.
Lemma Yebp {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yl s bs 72=Word(Yq r0) ->Ybi s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_&_&Gr&_).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(Yl s bs 72=Word(Yq y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(Ya9 s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma Yebq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->Yl s msg off=Word(Yq r0) ->Ybi s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Wl&Gr&_).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(Yl s msg 152=Word(Yq y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(Ya9 s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(Yl s msg 160=Word(Yq y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(Ya9 s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
  Definition Yebr(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma Yebs {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(Yebr bs tx msg) ->Yl s base off=Word(Yq r0) ->Ybi s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[Yebr List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as<- <- <-.
- exact(Yebp s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(Yebk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(Yebq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(Yebq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.
  Theorem Yebt {F}(s t:state 64 F)base off len hp stop:Yky s base off ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 -> (forall a,YC base len a ->memory t a=memory s a) -> (forall r b l a,Yl s base off=Word(Yq r) ->YaS s hp r ->YV r b l ->YC b l a ->memory t a=memory s a) ->Yky t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(Ydf t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r&S&Tr);exists r;split.
- unfold Yl in*;rewrite Kb;[exact S|].
unfold YC;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(YY9 t hp stop r);[|exact Le].
apply(YeU s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
    End QkJ.
Module Q5N.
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
Import QavS Qcc QaC Qcq Qas QqK QKv Qnh QDm QAw QbV Qbv QaH QfV QcU Qfn Qcb Qai QaD Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qbs Qaa QbL QaV Qvz QaL Qt8 Q6W QazT Qazj.
Open Scope N_scope.
Import Qae Qazk QEI Qdj QaL Qaa Qbs.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem Yebu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper tx log buf address fence first ak hpP,reached body sys Ybe wrapper/\reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid/\ Ya process(strlit "msg")msg/\Yhv process msg te/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YNC process tx log address/\ Yao process msg 152 first/\Yao process msg 160 ak/\ Yep process first/\Yep process ak/\ Yn process hpP/\w2n msg+176<=w2n first/\w2n first+88<=w2n ak/\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeZv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&Fields) &JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeZM wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YBr call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)Fields R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y7T wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YDs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yao process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
destruct(Ycxw input ctxt s0 k call msg lower D Full U P Time Msg)as(tab&ak&stop&S152&S160&WBase&WLow&WGap&Old&New).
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
assert(Cell:forall off,off+8<=176 ->Yl process msg off=Yl call msg off).
{ intros off Lo0;unfold Yl;rewrite Keep;[reflexivity|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->Yep call t ->Yep process t).
{ intros t Fit0 E0;unfold Yep,Yl in*;rewrite Keep;[exact E0|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(YaP _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold Yl in*;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import Qfv QaC.
  Import SiteTracker QaN QaH QhD Qcd QhN QaP Qam QaD QanY Qaj QJ QY QcU QbL QaI.
Example child_tail_shapes:YaA=Seq panLang.Skip(Seq preparation prepared) /\ prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq Yrg Yce)) /\ FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
  Theorem Yebv {F}(after t:state 64 F)ret rec:code after=Yi ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(YaA,after)=(Some(panSem.Return ret),t) -> (exists r u,evaluate(preparation,after)=(Some r,u)) \/exists t1 launch last,evaluate(preparation,after)=(None,t1) /\ reached YaA after Yce launch/\evaluate(Yce,launch)=(Some(panSem.Return ret),last) /\ (forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1/\memaddrs launch=memaddrs t1/\be launch=be t1.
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
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(YMO after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached YaA after q t1)R2 _ Sh2)as R2'.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Run1)as(a1&Skip1&Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as<-.
destruct(Ydr2 _ _ _ _ _ t1 t ret Run2)as(b&ls&rt&v&mid&last&En&G&Edge&Tail&Et).
pose proof(reached_child _ _ _ _ _ _ R3(Ytz _ _ _ _ Edge))as R4.
destruct En as(vs&Args&L&_).
pose proof(YpH _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(YfD v Shp)as(w0&Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY|++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd&_&Bb&_).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>YaE _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch&St&Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(YbQ _ _ _ _ _ _ Ea Ew St)as(_&_&Keep).
destruct(Ybm _ _ _ _ St)as(_&Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds&_&Bs&_).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.
  End Q5N.
Module Qb0o.
Import QjC QbC Qcw QZ Qes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT Qg7 Qhk Qcy Qdl Qau Qat QaK Qbh QaC Qa8 QdN.
Local Opaque Yi guestAst evaluate.
  Definition YUR {F}(s t:state 64 F)(r:table_instance):=forall b len x,YV r b len ->YC b len x ->memory t x=memory s x.
Lemma Yebw {F}(s:state 64 F)hp r:YaD s hp r ->YC6 s(Yq r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_&_&_&Min&_&_&_&_&Shape).
assert(LH:exists pos next,YdQ s tab ks ns ord pos size(8*lanes)(2*half) /\Ydj s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay&Head&_)|(pos&next& ((Lay&Head) &_) &_)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos&next&Lay&Head).
destruct Lay as((HR&NR&OR) &KL&KN&P&W& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YC6,YP0;cbn[Yq];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64/\8*lanes<dimword 64/\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Yebx {F}(s:state 64 F)hp h q r:YaD s hp q ->Ybi s h r ->Yq q=Yq r ->q=r.
Proof. intros A B E;rewrite<-(Yebw s hp q A),<-(Yrq s h r B);now rewrite E. Qed.
  Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\Yl s msg off=Word(Yq r).
    Lemma Yeby(a:word 64)k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small k)by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A)a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r/\YC6 s(Yq r)=r/\ w2n(Yq r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma Yebz {F}(s:state 64 F)msg hp owns L warm r:List.Forall2(YaV s msg)message_access_rows warm ->Yd6 s hp owns L ->(forall q,List.In q warm ->List.In q L) ->tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off&Off&Wslot) &Rd&_).
assert(Wm:exists q,List.In q warm/\Yq q=Yq r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(Yl s msg 152=Word(Yq y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(Yl s msg 160=Word(Yq y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q&Iq&Eq).
pose proof(Yebw s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma Yec0 {F}(s t:state 64 F)msg r:tracked s msg r ->YUR s t r ->(forall off,off=152 \/off=160 ->Yl t msg off=Yl s msg off) ->tracked t msg r.
Proof.
intros((off&Off&W) &Rd&Lo)Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->Yl t(Yq r)o=Yl s(Yq r)o).
{ intros o Ho;unfold Yl;apply(Kept(Yq r)88);[unfold YV,YIm,Ytg;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold YC;rewrite Yeby by lia;lia. }
rewrite<-Rd at 2;unfold YC6,YP0;rewrite !Cell by lia;reflexivity.
Qed.
  Theorem Yec1 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret r:YaW s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->(forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->tracked s msg r ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YUR s t r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(Yebz s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\List.In item(old++fresh) /\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre&item&post&ListEq&Iitem& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:Yq r<>Yq item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _(Yq r)Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Qb0o.
Module Qb0p.
Import Qas QbG QaC Qat QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Import Parameters.
Import QG Qak Qaj QQ QY Qgy Qg4 QaX Qae.
Import SourceSemantics.
Import Qac Qah Qbl QaT.
Import lemmas.
Import Qaw QZ Qax Qan Qdh Qhf QaD Qgr QbY Qab Qay Qau Qcg Qfw QbO Qa0 Qa8 Qcw.
Import alignment.
Import Qhp QhG QcX QlU.
Import Qh7 Qhx Qbk Qbe Q6t Qbc Qec QcU QbL QQu Q9V Qa9 QQl Qj9 QUK QhA QFK QDg QQf QAz QBo QZU QacQ.
Import Qcy Qau Qdl Qg7 QeF QqS QbO QbC QhV Qbb Qb0o.
  Lemma Yec2 {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,YC6,YP0,Yl;rewrite E;exact(fun T=>T). Qed.
Lemma Yec3 {F}(s:state 64 F)bs tx msg fence first owns r:YaW s bs tx msg fence first owns ->tracked s msg r ->exists hp,Yn s hp/\YaD s hp r/\Yav owns r.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Tr.
pose proof(Yebz s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I)Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma Yec4 {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:YaW s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 -> (forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->YUR s t r.
Proof.
intros G Tr O Out;destruct(Yec3 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold YC in C;[right|left];lia.
Qed.
Lemma Yec5 {F}(s t:state 64 F)bs tx msg fence first owns r:YaW s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) -> (forall hp,Yn s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->YUR s t r.
Proof.
intros G Tr O Low;destruct(Yec3 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydo s hp r b len Rd Sg)as(Lo&Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold YC in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma Yec6 {F}(s t:state 64 F)msg r:tracked s msg r ->YUR s t r ->w2n msg+176<=dimword 64 ->(forall a,YC msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(Yec0 s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold Yl;apply Msg;unfold YC;rewrite Yeby by lia;lia.
Qed.
Lemma Yec7 {F}(s:state 64 F)bs tx msg fence first owns:YaW s bs tx msg fence first owns ->w2n msg+176<=dimword 64/\w2n tx+72<=w2n msg.
Proof. intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&_);pose proof(w2n_lt first);lia. Qed.
Lemma Yec8 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row key name r:mapped s ->YaW s bs tx msg fence first owns ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->tracked s msg r ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YUR s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row)name tx(Yq item)key(proj1 M)Ts Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yec1 en fin bs tx msg fence first owns transaction_fields row(Yq item)key(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma Yec9 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)addr ret r:mapped s ->YaW s bs tx msg fence first owns ->w2n addr+20<=dimword 64 -> (forall a,YcM addr 20 a ->exists b len,owns b len/\YC b len a) ->Ya s(strlit "addr")addr ->tracked s msg r ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YUR s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp&old&fresh&warm&H&Al&End&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yec1 en fin bs tx msg fence first owns block_fields row(Yq item)addr(n2w 1)rv r Ge Member ltac:(discriminate)Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma YecA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:mapped s ->YaW s bs tx msg fence first owns ->let addr:=YD bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->tracked s msg r ->evaluate(Yec 40 "k",s)=(None,t) ->YUR s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(Yec8 s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Tr Run).
intros cell(j&J& ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YC;rewrite(YoB addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem YecB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret r:let buf:=YD bs in mapped s ->YaW s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->tracked s msg r ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YUR s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(Yec7 s bs tx msg fence first owns G)as(MsgFit&MsgAbove).
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd3w s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(Yec2 s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Yd3v entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;assert(Kz:YUR entry z r)by(apply(Yec4 entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));intros a Hor;apply Around;destruct Hor;[left|right];lia);assert(Tz:tracked z msg r)by(apply(Yec6 entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold YC in C;lia)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(YecA u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Tu Write)as Km.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma YecC input ctxt s0 k sys en last lower bs tx msg fence first(owns:word 64->N->Prop)rv h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yn en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in Hh,Hp;rewrite Hh in Hp;injection Hp as<-.
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem YecD input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW en bs tx msg fence first owns ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->tracked en msg r ->YUR en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(Yec5 en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold YbC;right;right;right;right;right;auto|].
intros h Hh;exact(YecC input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma YecE {F}(s t:state 64 F)bs tx msg fence first owns r:YaW s bs tx msg fence first owns ->tracked s msg r -> (forall hp,Yn s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YUR s t r.
Proof.
intros G Tr Low;destruct(Yec3 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydo s hp r b len Rd Sg)as(Lo&Hi).
unfold YC in C;apply(Low hp H);lia.
Qed.
Lemma YecF {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)r:YaW s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->tracked s msg r ->YUR s t r ->(forall a,YIy owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(Yec6 s t msg r Tr K(proj1(Yec7 s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem YecG input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->tracked st msg r ->YUR st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yj last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yec9 en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd3s en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YecF en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yj before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YecD input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yj last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yj before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yj en)x=memory st x);now rewrite Entry.
Qed.
Theorem YecH input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YUR ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yj mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yec8 mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd3q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(YecF mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Yll dispatch msg a \/YOK start bs a).
assert(Obs:forall a,protected a ->YIy owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YUa _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbC;right;right;right;right;right;auto.
+unfold YC;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7X _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaW result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YUR after result r).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yj result)x=memory after x);now rewrite Hit]].
change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yj m)msg r);rewrite Fm;exact Ta).
pose proof(Yec8 m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd3q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(YecF m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(YecG input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yd7e input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yj result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yj m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yec6 after result msg r Ta K5(proj1(Yec7 _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YUR result lookup r).
{ apply(YecE result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yec6 result lookup msg r Tr5 K6(proj1(Yec7 _ _ _ _ _ _ _ Gr)));intros a C;unfold YC in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YecB lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yj ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yj mark)x=memory ex x);now rewrite Entry.
Qed.
End Qb0p.
Module Q7B.
Import Base.
Import words alignment.
Import panSem.
Import Qcw QGk QoK Qat Qau Qa8.
Open Scope N_scope.
Theorem YecI hp row key lanes:aligned 3 key ->Yau row<=8*lanes ->w2n key+8*lanes<=w2n hp ->Yav(fun b len=>b=key/\len=8*lanes)row ->let a:=table_arrays_at row in YpV(Yq row)hp(array_keys a)(array_nodes a)(array_order a) (Yc5 a)(table_stride row)key(Yau row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+Yau row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,YcM key(Yau row)a ->w2n key<=w2n a/\w2n a+8<=w2n key+8*lanes).
{ intros a(j&J& ->);rewrite(YoB key(Yau row)j Width J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,YV row b len ->YcM key(Yau row)a ->YwA a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low&High).
pose proof(Apart key(8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold YU in Sep;unfold YwA;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+pose proof(Apart key(8*lanes) (array_keys(table_arrays_at row)) ((Yc5(table_arrays_at row)+1)*table_stride row) (conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold YU in Sep;lia.
+intros a WordAt.
exact(conj(Away _ _ _(or_introl(conj eq_refl eq_refl))WordAt) (conj(Away _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))WordAt) (conj(Away _ _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt) (Away _ _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End Q7B.
Module QP1.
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
Import QN QT Qae Qad QQ Qaj Qab QJ QWB Q7B QsM QcN Qau Qat QqD QaD Qi7 QZ QU.
Local Opaque Yi guestAst evaluate.
Example warm_address_facts:Yh guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set") [panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma YecJ {F}(x:state 64 F)g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->Yl x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
  Theorem YecK {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaS t stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)r ->YC base bytes cell ->memory t cell=memory s cell) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydv s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(YecJ s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaS e2 hp r)by exact(Yij s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(YecI hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(Yea2 e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop&r' &Pt&At' &Span&Ea&Eb&Es&Tr' &ApT).
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold Yn;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(Yij z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(Yla e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3(proj1(YfK _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YecL {F}(x y:state 64 F)(arg:exp 64)child r hp a:mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yl x child 168=Word(Yq r) ->YaS x hp r ->Yn x hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaS y stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)r ->YC base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b&ls&rt&v&z&En&Body& ->).
destruct(Ydv x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)as(a' & -> &Ea' &Ha).
rewrite Ea in Ea';injection Ea' as<-.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YecK e z child r hp a v M Ev Slot Ha(Yij x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)as(stop&r' &Pt&At&Span&E1&E2&E3&Tr' &ApT&Keep&Dm&Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(Yij z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import Qj1 Qlc.
  Lemma YecM {F}(s:state 64 F)h0 r a:YaS s h0 r ->w2n h0<=w2n a ->Yav(fun b len=>b=a/\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(Yjm s h0 r c k Tr Sg);unfold YU;lia. Qed.
  Theorem YecN {F}(x y:state 64 F)(arg:exp 64)child r h0 h1:mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->Yl x child 168=Word(Yq r) ->YaS x h0 r ->aligned 3 h0 ->Yn x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n Yy ->Yau r<=24 ->evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->exists stop r',Yn y stop/\aligned 3 stop/\w2n h1<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaS y stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->Yav X r') /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->Yav(fun c k=>c=base/\k=bytes)r ->YC base bytes cell ->memory y cell=memory x cell) /\ memaddrs y=memaddrs x/\be y=be x/\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(YecL x y arg child r h1 h0 M Ea Ev Slot(Yrw x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit(YecM x h0 r h0 Tr(N.le_refl _))Call).
Qed.
  End QP1.
Module Qb0q.
Import QaC Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT QaL.
Import lemmas.
Import QZ Qhf QbY Qab Qbh Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import Qdl QZs Qg7 Qao Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qfv.
Import FrameIterationWork QfG.
Import QTP Qgb.
Import asm.
Import QbL QaZ Qrl Qbb Q5x.
Import ffi.
Import Qzk Qex QvO Qa6 Qa3 Qa4 QhS Qdu QF5 QxB QWM QaMt.
Import QcN Qfk Qcy Qb0o Qb0p.
  Import Qavj.
Lemma YecO {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->YaS s h r ->Yl s msg off=Word(Yq r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(Yrq s h r(proj1 Tr))|]].
destruct r as[tab size lanes[ks ns ord half]];destruct Tr as((_&_&_& (_&_&_&_&_&pos&next&live&slots&Lay&_)) &_).
cbn[Yq table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.
Lemma YecP {F}(s:state 64 F)msg items rest aa ak:List.Forall2(YaV s msg)message_access_rows items ->List.NoDup(map Yq(rest++items)) ->Yl s msg 152=Word aa ->Yl s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(Yl s msg 152=Word(Yq x))in X;change(Yl s msg 160=Word(Yq y))in Y.
rewrite X in A;rewrite Y in K;injection A as<-;injection K as<-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map Yq[x;y])).
{ clear - ND;induction(map Yq rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem YecQ {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YaW s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaS s h r ->Yl s msg 160=Word(Yq r) ->YaS t h r/\Yl t msg 160=Word(Yq r) /\YaW t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(YeEZ s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)as(hp&old&fresh&warm&H&Block&Fresh&Warm&Gr&ND&Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(YecO s h r msg 160(or_intror eq_refl)Tr AK)as Track.
pose proof(Yebz s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(YecP s msg warm(old++fresh)tab(Yq r)Warm ND AA AK)as Ne.
destruct(Yd6s s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)as(_&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact(YeU s t h r Tr Dom Byte(fun b len a=>Peer r b len a(Sub r In)Ne))|split;[|exact Gt]].
pose proof(Yec7 s bs tx msg fence first owns G)as(Mf&_).
pose proof G as(h0&old0&fresh0&warm0&H0&A&Limit&BsF&TxF&Fence&Top&Further&_).
unfold Yl;rewrite(Keep fence(w2n first-w2n fence)_ Reg);[exact AK|].
unfold YC;rewrite Yo by lia;lia.
Qed.
End Qb0q.
Module Q6P.
Import QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU QaS ProtectedGlobal Qav.
Import Parameters.
Import QG QQ QY Qgy Qg4 QaX Qae Qad QbI.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qhf Qcv QbY Qab Qau Qfw QbO Qa8 Qcw Qat.
Import alignment.
Import QbC Qch QcX Qa9 Qdl QbU QZs QacC QER Qg7 QacG QhA Qbm Qmm QacH Q7e QacK QacM QacN Qca Qao Qlh Q2s QMu Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qfv.
Import FrameIterationWork QfG.
Import QTP Qgb.
Import asm.
Import QbL QND QpL QjY QxD QaZ Qrl Qbb Qbc QacD.
Import ffi.
Import Qzk Qex QvO Qa6 Qa3 Qa4 Qa2 Qck QbD QhS Qdu QcZ QEC QF5 QxB QWM QkG QaMt Qac2.
Import Q6h QZU Q7l QDm Qod QcN Qfk Qlc Qj1 QbO Qfe Qfj Qcv QaS QbU QP1 Qb0o Qb0p.
  Import Qb0q.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma YecR {F}(s:state 64 F)h r msg:YaS s h r ->Yl s msg selected=Word(Yq r) ->tracked s msg r.
Proof. exact(YecO s h r msg selected selected_access). Qed.
Lemma YHw {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma YecS(msg:word 64)off:w2n msg+176<=dimword 64 ->List.In off[104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !Yeby in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YecT {F}(s t:state 64 F)bs tx msg fence first owns r:YaW s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) -> (forall hp,Yn s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->YUR s t r.
Proof.
intros G Tr Reg Low;pose proof(Yec7 s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
destruct(Yec3 s bs tx msg fence first owns r G Tr)as(hp&H&Rd&Ap).
intros b len x Sg C;pose proof(Ydo s hp r b len Rd Sg)as(Lo&Hi).
unfold YC in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite Yeby in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YecU {F}(s t:state 64 F)bs tx msg fence first owns hp:YaW s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->Yl t msg selected=Yl s msg selected.
Proof.
intros G H Obl;pose proof(Yec7 s bs tx msg fence first owns G)as(Fit&_).
pose proof G as(h0&o&f&w&H0&Al&Lim&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
unfold Yl;apply Obl;[rewrite Yeby by lia;lia|intros off In;exact(YecS msg off Fit In)].
Qed.
Theorem YecV {F}(en s t:state 64 F)child bs tx msg fence first(owns:word 64->N->Prop)r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Ype s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Ype,s)=(None,t) ->tracked s msg r ->YUR s t r/\Yl t msg selected=Yl s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbN k _(YbK k 0)Ype Checks s t _(YJ _ _(proj1 M)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(YecT s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(YecU s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem YecW {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv r:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Yf1 s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->YUR s t r/\Yl t msg selected=Yl s msg selected/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbN k _(YbK k 6)Yf1 Checks s t _(YJ _ _(proj1 Me)_ _ At)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yej Yf1 s(Ynp a(memory s a))Yf1).
{ refine(YzC _ _ _(Yx2 a(memory s a))Y3t _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y3t in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynp in*;rewrite(Yd6l en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I). }
split;[apply(YecT s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold Yn in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(YecU s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma YecX {F}(u v:state 64 F)child fee:YH child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6q fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&Gl&Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YecY {F}(copied last:state 64 F)child tab(key stop:word 64)bs tx msg fence first(owns:word 64->N->Prop)(h:word 64)r:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yl copied msg 152=Word tab ->YaW copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->YaS copied h r ->Yl copied msg selected=Word(Yq r) ->w2n h<=w2n key ->(selected=152 ->Yau r<=24) ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\ exists top r',YaS warmed top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl warmed msg selected=Word(Yq r) /\forall hp,Yn warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>YaS s h r/\Yl s msg selected=Word(Yq r) /\forall hp,Yn s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',YaS s top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl s msg selected=Word(Yq r) /\forall hp,Yn s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,Yn copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1&o&f&w&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hp,H1;rewrite Hp in H1;injection H1 as<-;pose proof(Bounds _ _ Room);lia. }
refine(Yd7C copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(YeU copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+unfold Yl;rewrite Mem;exact W.
+intros hp Hp;apply Heap0;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs&Ws&Hs).
destruct(YecX s t child fee Fr Ms Es Fee)as(Low&Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom&_&Byte&_).
pose proof Gs as(h1&o&f&w&H1&_&L1&_&_&_&Top&First&_).
pose proof(Hs h1 H1)as Hh;change(w2n Yy)with scratchStart in L1.
split;[|split].
+apply(YeU s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(Yjm s h r b len Trs Sg);unfold YC in C;lia.
+unfold Yl;rewrite Low;[exact Ws|].
pose proof(Yec7 s bs tx msg fence first owns Gs)as(MF&_);rewrite Yeby by lia;lia.
+intros hp Hp;apply Hs;unfold Yn in*;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs&Ws&Hs).
destruct selected_access as[Chosen|Chosen].
+unfold after;rewrite Chosen in*.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1&o&f&w&H1&A1&L1&BsFit&TxFit&Fence&Top&First&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds _ _ Room)as(_&_&KeyTop).
pose proof(Yrw s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:Yl s child 168=Word(Yq r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(YecN s t(Var Local(strlit "daddr"))child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia)L1(Bytes eq_refl)Warm)as(top&r' &Pt&_&_&E1&E2&_&Tr' &_&Frame&_&_&_).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
*assert(Trk2:tracked s msg r)by(apply(YecO s h r msg 152(or_introl eq_refl)Trs);rewrite<-Et;exact Vs).
destruct(Yec3 s bs tx msg fence first owns r Gs Trk2)as(hp&_&_&Ap).
pose proof(Bounds _ _ Reg)as(Fb&Fl&Ft).
pose proof(Yec7 s bs tx msg fence first owns Gs)as(MF&_).
unfold Yl;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->)Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold YC;rewrite Yeby by lia;lia.
*intros hp Hp;unfold Yn in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+unfold after;rewrite Chosen in*.
destruct(YecQ s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs Bs Tx Reg Fit Query Warm Trs Ws)as(Tt&SlotT&Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top&o&f&w&Pt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
unfold Yn in H,Pt;rewrite H in Pt;injection Pt as<-;pose proof(Limits _ _ Room);lia.
- intros s(Trs&Ws&Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma YecZ:check_marks[] (Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma Yeca:Yg5(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma Yy5:excludes_site YmI YmR(Yh guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem Yecb input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\ YaW post bs tx msg fence first owns/\YUR warmed post r/\Yl post msg selected=Yl warmed msg selected/\ (forall low,YaK low(globals warmed) ->YaK low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yec7 warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YecH input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call Tr)as Ks;destruct(Yd80 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaK low(globals ex) ->YaK low(globals ef))by(intros low L;exact(Yh2 _ ex ef low val(proj1 Mw)YecZ Yeca Yy5 L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yl;apply Wd;left;unfold YC;rewrite Yeby by lia;lia.
Qed.
Theorem Yecc input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu gate child msg ->evaluate(YfL,gate)=(YdN false rv,ended) ->YaS gate h r ->Yl gate msg selected=Word(Yq r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yau r<=24) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->YaW u bs tx msg fence first base ->YaS u top r' ->Yq r'=Yq r ->Yau r'=Yau r ->Yl u msg selected=Word(Yq r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(YecR u top r' msg Tu);rewrite E1;exact Wu).
destruct(YecW start en u ended lower child bs tx msg fence first base rv r' M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(YeU u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yec7 gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YHw _ _ _ _ Where)as Bc.
assert(Trc:YaS copied h r).
{ apply(YeU gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjm gate h r b len Trg Sg);unfold YC in C;lia. }
assert(Wc2:Yl copied msg selected=Word(Yq r)).
{ unfold Yl;rewrite Around;[exact Wg|left;rewrite Yeby by lia;lia]. }
destruct(YecY copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(YecR warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(Yecb input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaS post top r1)by(apply(YeU warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yl post msg selected=Word(Yq r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(YecR post top r1 msg Trp);rewrite E1;exact Wp).
destruct(YecV en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaS z top r1)by(apply(YeU post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yl z msg selected=Word(Yq r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd7N en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaW end_arm bs tx msg fence first base).
{ change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YB8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yj end_arm=Yj z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaS end_arm top r1).
{ apply(YeU z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yl end_arm msg selected=Word(Yq r))by(change(Yl(Yj end_arm)msg selected=Word(Yq r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yj end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem Yecd input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->YaS en h r ->Yl en msg selected=Word(Yq r) ->Yn en h ->(selected=152 ->Yau r<=24) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yj ex=Yj en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaS ex h r).
{ apply(YeU en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(YecR ex h r msg Trx);change(Yl(Yj ex)msg selected=Word(Yq r));rewrite SFx;exact W).
pose proof(YecH input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaS ef h r)by exact(YeU ex ef h r Trx Dom Byte Ks).
assert(Hx:YaK(w2n h)(globals ex)).
{ change(YaK(w2n h)(globals(Yj ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yh2 _ ex ef(w2n h)val(proj1 Mx)YecZ Yeca Yy5 Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ destruct(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yj gate=Yj ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaS gate h r).
{ apply(YeU ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yl gate msg selected=Word(Yq r)).
{ unfold Yl;rewrite Obs;[exact W|left;unfold YC;rewrite Yeby by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yj gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(Yecc input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yj ended=Yj z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(YeU z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yl(Yj ended)msg selected=Word(Yq r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yj ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q6P.
Module Q8S.
Import QDm Qbs QaC QaH QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qgy QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbC QbL QsJ QAz QcX Qnh Qfv QfG QxQ Qdg Qbm Qacd Qmm QA0 Qca QkG Qa9.
Import extra.
Import option.
Import Qap Qaz QbZ Qao QaP Qas Qt8 Qdj.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Qazp QxQ QA0 Qgm Qca QcN Qfk Q6P.
  Lemma Yece {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yl s msg 152=Word tab ->Yep s tab ->exists hp q,Yn s hp/\YaS s hp q/\Yq q=tab/\Yau q<=24.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_&S0) &Size&_);change(Yl s msg 152=Word(Yq y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base&W&St&C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(YKU _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma Yecf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yl s msg 160=Word tab ->Yep s tab ->exists hp q,Yn s hp/\YaS s hp q/\Yq q=tab.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Slot Empty.
destruct(Ybq s msg message_access_rows warm(Build_record_table 160 52 56 4)Warm(or_intror(or_introl eq_refl)))as(pre&item&post&Formula& (Cell&Width&Stride)).
destruct Cell as(_&W);change(Yl s msg 160=Word(Yq item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base&Wide&St&C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(YKU _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import QDg.
Theorem Yecg selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->YaS s h r ->Yl s msg selected=Word(Yq r) ->Yn s h ->(selected=152 ->Yau r<=24) ->evaluate(preparation,s)=(None,t1) ->Yc8 t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaS t1 top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl t1 msg selected=Word(Yq r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(YaB YE preparation s)as(j&Wk).
destruct(YCC s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd3Q s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(YeU s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yl;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(Yea1 s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime.
destruct(evaluate(YaA,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:YgG dispatch(child+n2w 168)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaS dispatch h r).
{ apply(YeU s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yl dispatch msg selected=Word(Yq r))by(unfold Yl;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(Yecd selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(Yd82 input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd3Q ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(YeU ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yl;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
  End Q8S.
Module Q9W.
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
Import QazH Qca QbK Qd7 QAl QZ QQ QaH Qcd QT QN QaA QCA Qaj Qab QJ QaD.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Theorem Yech {F}(x y:state 64 F)child rec:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd9 child ->empty_word x -> (Ykt x child \/exists m,Yl x child 112=Word m/\YdE0 y x m) ->evaluate(start_call,x)=(None,y) ->YeYg x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_&Ey).
rewrite(proj1 Mx),Yapc in L;injection L as<- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in*.
assert(Men:mapped en)by exact Mx.
assert(Same:Yx y=Yx z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m&Ptr&C)].
- exact(YeYf en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(YdE1 y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm&Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byt&_).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(YeYc en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
      Lemma Yeci {F}(launch t:state 64 F)ret:evaluate(Yce,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(YpM,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(YaE start_call YpM launch t ret eq_refl Run). Qed.
End Q9W.
Module Q81.
Import QaH.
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
Import QbL Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaH QJ Qfv QbL.
Import alist.
Import QG.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import QCQ QfG.
  Lemma Yecj {F}(o:state 64 F)body ls rt:code o=Yi ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->body=YfN/\exists msg,Ya o(strlit "msg")msg.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(YfN,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfD v(eq_sym Sh))as(w& ->);exists w;exact V.
Qed.
  End Q81.
Module Q9X.
Import QaH.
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
Import QG Qaj QaW QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QcC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qaq QcC QaH QG Qaj.
Import asm.
Import QbL QU QaW.
Import QdV QaX QcC.
Local Opaque Yi guestAst.
  Theorem Yeck {F} mark fn body arg sites(start en:state 64 F):YbSL mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygi _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSH in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUM fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfD v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|reflexivity]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  End Q9X.
Module Qb0r.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qa0 Qc4 QaL Qbk QpL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhr Qd4 Qaf QY QjY QdV QaRI QxE QcX QaX QwG Qai QAz QaYP Qfq Qj2 Qan QcH QMA Qah Qaw QTG QaNm QaYC QaYR QaYS.
Import SourceSemantics.
Local Opaque guestAst.
Import Q6u QjO.
Theorem Yecl input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhS wrapper ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yl5 ready/\follows_route YHt Yl5 ready YhS wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya sys(strlit "target")target/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Ytu st owner ct ce/\YSd st owner tab cur ct ce/\ (forall h,Yn fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\ forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\ (112<=w2n owner ->block_prefix_frame sys st owner) /\ (Ytu fin owner ct ce ->Ytu lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YF4 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YF4 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YSd fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YSd lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Ycto start wrapper(proj1 M)Site)as(sys&mid&ex&ef&target&ev&mark&after&Root&Path&New&ExFrame&_&Target&Key&E&Mark&FirstVisit&result&value&Tail&Time&lookup&codefin&cv&Look&Code&CodeKey& (ready&AtReady&ReadyPath&ReadyFrame) &Credit&Slice&Mem&Carry).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M B Root New E Key Mark)as(owner&hp&src&frontier&Map&Low&Before&Sh&Lim&G&Hp&Slot&Live&Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w&endp& (Field&WriteFit&ks&ns&ord&half&Lay&Head&Empty&_) &Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&rv&z&Ent&Ev&Fr&Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yj mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YJ _ _(proj1 M)_ _ Root). }
destruct(YcuQ _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second&done_&fin&rv&K&Frame&Run&DoneVisit&Rest&FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yn second hp)by(change(Yn(Yj second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YOB _ _ _ _ _ Path).
destruct(Ycub start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base&Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct&ce&Later&Gap&Bound').
assert(Row:YBP done_ owner ct ce cr).
{ apply(Ycam second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold Ylj;lia|cbv[cr record_offset];lia|change(Yao(Yj second)owner 8 src);rewrite Frame;exact Slot|change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live|change(YBP(Yj second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YcQ6 start sys mid M B Fresh New)as(o&h&Tx&Hmid&Align&Size&Ordered).
pose proof(YcuU start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold Yn in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as<-.
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&Ptr&Floor&_).
unfold Yn in Ptr,Base;rewrite Ptr in Base;injection Base as<-.
assert(Older:w2n target+27<=w2n base)by(exact(Ycuq input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yao second base 8 src)by(change(Yao(Yj second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YIB second h src 20 24).
{ change(YIB(Yj second)h src 20 24);rewrite Frame;change(YIB after h src 20 24).
destruct Live as(ks' &ns' &ord' &half' &pos' &next' &R&N&Count&Positive&Ak&An&Ao&End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Ycur second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur&Hcur&Al&Limit&Ts&Slot' &L).
assert(Ls:YIB second frontier src 20 24)by(change(YIB(Yj second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(YcTs second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other&Hother&Own).
unfold Yn in Hother,Hcur;rewrite Hcur in Hother;injection Hother as<-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YCv _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+destruct(Ydi second done_ None _ _ Run)as(pc&l&sh&r&z&Ent&Ev&Fr&Loc);unfold Ya;rewrite Loc;exact K.
+assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yn fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin/\be lookup=be fin/\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result f)by(change(Yn(Yj result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n&Pn&FitsN&Tf&Df&Bf&Keep).
change(memaddrs lookup=memaddrs(Yj fin) /\be lookup=be(Yj fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yj fin)a);rewrite<-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
*intro Rf;apply(Carry h base ct ce);[change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yn(Yj ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(Ytu(Yj result)base ct ce);rewrite FinalFrame;exact Rf].
*split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++change(Yn(Yj result)f);rewrite FinalFrame;exact Hf.
++change(YF4(Yj result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yj ex));rewrite ExFrame;exact(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yn result floorp)by(change(Yn(Yj result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next&Hn&OrderedEnd&Tsame&Dom&Byte&Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YSd result base src cur ct ce)by(change(YSd(Yj result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(Ycun result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
Theorem Yecm input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhS wrapper ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock wrapper ->exists sys st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yl5 ready/\follows_route YHt Yl5 ready YhS wrapper/\Yj ready=Yj codefin/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin/\ Yn st cur/\aligned 3 cur/\w2n cur<=w2n Yy/\ Ya st(strlit "addr")target/\Yn sys owner/\clock wrapper<=clock sys/\Ytu st owner ct ce/\YSd st owner tab cur ct ce/\ (forall limit,w2n limit<=w2n owner ->YcB sys limit ->YcB st limit) /\ (Ytu fin owner ct ce ->Ytu lookup owner ct ce) /\ (forall h lim bs bt,Yn fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YF4 fin lim bs bt ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YF4 lookup lim bs bt) /\ forall h,Yn fin h ->w2n cur<=w2n h<=w2n Yy ->YSd fin owner tab cur ct ce ->exists next,Yn lookup next/\w2n h<=w2n next<=w2n Yy/\YSd lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(Yecl input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&tab&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&TargetSys&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17(split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs&bt&_&_&Low&Gap&Fit&_);assert(112<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End Qb0r.
Module Qb0s.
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
Import QG QN QT QJ QQ Qac Qad Qae Qce QaT QaL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qc8 QcX QaX Qag Qai Qj9 Qah Qaf QaV.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QhG QlU QaNj QcH QqS QTG Qhp Qyo.
Theorem Yecn input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcB st limit ->w2n limit<=w2n owner ->YSd st owner tab hp ct ce ->Yn st hp ->w2n hp<=w2n Yy ->YSd t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&block&B&Slot&Low&Gap&Fit&All).
assert(Empty:YAM st limit block 20 24 YBh)by(first[exact All|exact(proj1 All)]).
destruct(Yqn block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- change(YSd(Yj t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yao en bs 72 block)by(change(Yao(Yj en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:YAM en limit block 20 24 YBh)by(change(YAM(Yj en)limit block 20 24 YBh);rewrite Fr;exact Empty).
destruct(YcTg en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G&_).
assert(Re:YSd en owner tab hp ct ce)by(change(YSd(Yj en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(YcQ4 en fin bs block limit 20 24 v Me Be Se Te Read)as(_&_&Keep).
assert(Rf:YSd fin owner tab hp ct ce)by(apply(Ycun en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:YSd before owner tab hp ct ce)by(change(YSd(Yj before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:Yn before hp)by(change(Yn(Yj before)hp);rewrite Next;change(Yn fin hp);unfold Yn;rewrite G;change(Yn(Yj en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(YcvV input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older);rewrite Bb in Bo;injection Bo as<-.
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
change(YSd(Yj t)owner tab hp ct ce);rewrite Eq;change(YSd last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
apply(Ycun before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,before)C eq_refl _ _ End).
+intros a Lo Room _;apply(YkG before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End Qb0s.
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
Import QG QN QT QJ QQ Qac Qad Qae Qce QaT QaL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qc8 QcX QaX Qai Qj9 QaS Qfq QMA Qah QaV.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qaa QaZJ QhG QlU QaNj QcH.
Theorem Yeco input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->Ya st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcB st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->Ytu st owner ct ce ->YaK(w2n hp)(globals st) ->Ytu t owner ct ce/\exists bs tab cur,Yn t cur/\w2n hp<=w2n cur<=w2n Yy/\YF4 t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R(base&Ptr&Floor&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs&tab&B&Slot&Low&Before&Fit&All).
assert(Empty:YAM st limit tab 20 24 YBh)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:YF4 st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(Yqn block_lookup_tail st st t addr rv(reached_root _ _) (proj1 Ms)K Run)as[Eq|(en&fin&before&last&v&ReadAt&Fr&Actual&Read&Next&_&AfterAt&End&Eq)].
- split;[change(Ytu(Yj t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(Yn(Yj t)base);rewrite Eq;exact Ptr|split;[lia|change(YF4(Yj t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:Yao en bs 72 tab)by(change(Yao(Yj en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:YAM en limit tab 20 24 YBh)by(change(YAM(Yj en)limit tab 20 24 YBh);rewrite Fr;exact Empty).
destruct(YcTg en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G&Lt).
assert(Re:Ytu en owner ct ce)by(change(Ytu(Yj en)owner ct ce);rewrite Fr;exact R).
assert(O:YcS0 en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite Yo by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(YcS1 en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:Ytu before owner ct ce)by(change(Ytu(Yj before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:YF4 before limit bs tab)by(change(YF4(Yj before)limit bs tab);rewrite Next;exact Lt).
assert(H:Yn before base)by(change(Yn(Yj before)base);rewrite Next;change(Yn fin base);unfold Yn;rewrite G;change(Yn(Yj en)base);rewrite Fr;exact Ptr).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(YaP _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(YcvV input ctxt s0 k sys after_block_read before D Root Sub)as(b&nib&Bo&Nib&Older).
rewrite(proj1 Lb)in Bo;injection Bo as<-.
pose proof(YcvY input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia)ltac:(lia)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Prev Saved End ltac:(lia))as Rlast.
destruct(YcxS input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia)Lb Prev Saved End ltac:(lia))as(h&Hp&Bounds&Final).
split;[change(Ytu(Yj t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(Yn(Yj t)h);rewrite Eq;exact Hp|split;[lia|change(YF4(Yj t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End Qb0t.
Module Qb0u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qat Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx QdN.
Import lemmas.
Import panLang.
Import Qgl.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QMA Qbb Qmu QaYU Q9U.
Lemma Yecp {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64) (owns:word 64->N->Prop):YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp -> (forall b len,owns b len ->w2n hp<=w2n b) ->Ywl owns tab stride ks ns ord cap.
Proof.
intros((_&Nend&_) &Gap&Kend&_)End Above b len Own;specialize(Above _ _ Own).
unfold YoM;repeat split;right;lia.
Qed.
Lemma Yecq {F}(s:state 64 F)hp bs tab(owns:word 64->N->Prop):YF4 s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->Yzf s hp bs tab owns.
Proof.
intros(B&S&Low&Gap&Fit&Shape)Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_)|(ks&ns&ord&half&pos&next&Ready&Props)].
+left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(Yecp s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_&_&_&_&_&_&End);exact(Yecp s _ _ _ _ _ _ _ _ hp owns(proj1(proj1 Ready))End Above).
Qed.
Theorem Yecr {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ytu s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->YF4 s limit bs bt ->w2n limit<=w2n buf ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YF4 t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(YcTp t limit bs bt owns).
exact(Ycuw s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End(Yecq s limit bs bt owns Layout(fun b n A=>A))Before ltac:(unfold owns;lia)Run).
Qed.
End Qb0u.
Module QYy.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qbx Qgy Qg4 QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG Qfq.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac Qhf Qan Qbx QbY QdW QdV QMA QPV Qfq QjY QaYJ Qu6 Qab Qb0r QTG QaYV Qb0s Qb0t Qb0u QQu.
Theorem Yecs input ctxt s0 k wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhS wrapper ->lower<=clock wrapper ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists sys ready,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yl5 ready/\follows_route YHt Yl5 ready YhS wrapper/\ ((exists bs bt buf owner addr ct ce limit next,Yn ready next/\w2n next<=w2n Yy/\w2n limit<=w2n next/\(w2n buf+64<=w2n owner/\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\ YF4 ready buf bs bt/\YSd ready owner addr limit ct ce/\(Ytu ready owner ct ce \/Ycap ready owner ct ce)) \/exists first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first/\Yctq first sys).
Proof.
intros D start Site Cut U P.
destruct(Yecm input ctxt s0 k wrapper lower D Site U P Cut)as(sys&st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&limit&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&Target&Base&SysTime&Cr&Ar&Prefix&Carry&Slice&AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(YcuH input ctxt s0 k sys lower D Root ltac:(lia)U P)as(first&buf&Visit&Key&Shape&Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcuG start sys M(Yac _ _ _ D)Root)as(key&base&H&Gap&Stable).
unfold Yn in H,Base;rewrite Base in H;injection H as<-.
pose proof(Stable _ _(reached_root _ _))as B;rewrite Key in B;injection B as<-.
pose proof(Prefix buf ltac:(lia)Shape)as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
pose proof(Yecn input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia)U P St ltac:(lia)Ar Ptr Hi)as Rf.
assert(Credit:YaK(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(Yeco input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia)U P St ltac:(lia)ltac:(lia)Limit Cr Credit)as(R&bs&bt&cur&Ph&Bounds&L).
destruct(AM cur Ph Bounds Rf)as(next&Pn&Room&A').
destruct(Slice cur buf bs bt Ph(proj2 Bounds)ltac:(lia)L)as(n&Other&_&Bl).
unfold Yn in Pn,Other;rewrite Pn in Other;injection Other as<-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b&x&_&_&Low&Gap' &Fit&_);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(Ycuy lookup codefin next owner ct ce buf cv addr limit Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)A' Code)as Adone.
pose proof(Yecr lookup codefin next owner ct ce buf cv bs bt buf Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Bl(N.le_refl _)Code)as Bdone.
destruct(YcuX lookup codefin next owner ct ce buf cv Ml Pn(proj2 Room)Rl Low ltac:(lia)ltac:(lia)Sk ltac:(lia)Code)as(Post&Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(Yn(Yj ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap(Stable _ _(reached_trans _ _ _ _ _ _ Ready(YdH _ _ _ _ _ Route))))|]]]].
change(YF4(Yj ready)buf bs bt/\YSd(Yj ready)owner addr limit ct ce/\(Ytu(Yj ready)owner ct ce \/Ycap(Yj ready)owner ct ce));rewrite Frame;auto.
Qed.
End QYy.
Module Q9Y.
Import QDm QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qbv.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaL.
Import lemmas.
Import QZ.
Import alignment.
Import Qnh Qfv QfG.
Import extra.
Import option.
Import Qdj.
Import asm.
Import list.
Import alist.
Import Qb0o.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH.
Import asm.
Import QaX QZ Qbv.
Import Parameters.
Import lemmas.
Import extra.
Import option.
Import SourceSemantics.
Import QaL.
Import alignment.
Import Qnh Qbv QDm Qdj QaL Qb0o.
Local Opaque Yi guestAst.
  Definition Yect {F}(s:state 64 F)(msg bs te tab ak:word 64):=Yhv s msg te/\Yao s msg 152 tab/\Yao s msg 160 ak/\ Yep s tab/\Yep s ak/\Ygt s msg bs.
Lemma Yecu {F}(s t:state 64 F)msg bs te tab ak(h:word 64):Yect s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->Yect t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->Yl t b off=Yl s b off).
{ intros b off B;unfold Yl;apply Keep;rewrite Yeby by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold Yep in*;rewrite Cell by lia;exact E1|].
split;[unfold Yep in*;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma Yecv {F}(s t:state 64 F)msg bs te tab ak:Yect s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->Yect t msg bs te tab ak.
Proof.
intros((Mf&Gap&Mte&Zte) & (D1&C1) & (D2&C2) &E1&E2& (ptr&Pl&Ph&R24&R32&R104&R136&Rz))Mem Dm.
unfold Yect,Yhv,Yao,Yep,Ygt,Yl in*;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma Yecw {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]YdR s q t ->t=s.
Proof.
intros(b&u&Db&Run&b2&u2&Db2&Run2&_& ->).
rewrite(proj2 YrZ)in Db;cbn[descend]in Db;injection Db as<-.
rewrite(proj2 YrZ)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
  End Q9Y.
Module Qb0v.
Import Qbs Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QbG QbL.
Definition Yecx {F}(s:state 64 F)bo:=exists bs pl rows n arr,sourceBase<=w2n bs/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\YGU s bs pl rows n bo arr/\ w2n YG<=w2n bs/\w2n bs+80<=w2n(YD bs) /\w2n(YD bs)+64<=w2n bo.
End Qb0v.
Module Qb0w.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qb8 QdW QdG Qab QfU Qau Qcg Qfw QbG Qb0v.
Theorem Yecy input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first bo,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\Yecx first bo/\ (first=sys \/Y3b Yk7 b Yon first sys).
Proof.
intros D start Sys Cut U P.
destruct(Ycxi input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym4 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycxr b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&Bs&_&_&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&Fields&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qb0w.
Module QLe.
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
Import Qav QaH QG.
Import asm.
Import QbL QhS QaM QdV QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbL QhS QaM QbH Qav Qdy QdV QaX Qbp.
  Fixpoint psize(p:prog 64):nat:=match p with|Seq a b|If _ a b=>S(psize a+psize b) |Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a) |_=>1 end.
Definition Yrj f(b:prog 64):bool:=match FLOOKUP Yi f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],_=>true|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b|conditional_yes::r,If _ a _=>route_distinct r a|conditional_no::r,If _ _ b=>route_distinct r b|declaration_tail::r,Dec _ _ _ b=>route_distinct r b|binding_tail::r,DecCall _ _ f _ b=>Yrj f b&&route_distinct r b|_,_=>false end.
Lemma Yecz {F}(s:state 64 F)f args b1 ls1 rt1 b2 ls2 rt2:QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2/\ls1=ls2/\rt1=rt2.
Proof. intros(v1&A1&L1&_)(v2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma Yed0 {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Yrj f b=false.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L;unfold Yrj.
destruct(FLOOKUP Yi f)as[[ps[body r]]|];[|discriminate L].
destruct(_&&_)%bool;[injection L as ->_ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma Yed1 {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma Yed2 {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma Yed3 {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as<-;reflexivity.
Qed.
Lemma Yed4 {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma Yed5 {F} k sh f args q(s u1 u2:state 64 F):code s=Yi ->Yrj f q=true ->child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yed0 _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1&l1&r1&v1&z1&E1&V1& ->).
destruct(L _ R2)as(b2&l2&r2&v2&z2&E2&V2& ->).
destruct(Yecz _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- &_).
rewrite V1 in V2;injection V2 as<- <-;reflexivity.
Qed.
Strategy opaque[Yrj].
Theorem Yed6 {F} ds:forall p(s t1 t2:state 64 F)q,code s=Yi ->route_distinct ds p=true ->follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_& <-);destruct F2 as(_& <-);reflexivity|].
destruct F1 as(b1&u1&D1&R1&T1);destruct F2 as(b2&u2&D2&R2&T2).
rewrite D1 in D2;injection D2 as<-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as<-;cbn[route_distinct]in Dst;try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(Yed1 _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(Yed2 _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yed4 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yed4 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yed3 _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
- rewrite(Yed5 _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _(YfB _ _ _ _ C R2)Dst T1 T2).
Qed.
  Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(YaF YN6 sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque[sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with|[],DecCall _ _ f _ q=>YN6 p&&sys_allowed f&&excludes_site YN6 sys_allowed q|seq_first::r,Seq a b=>negb(YN6 p) &&excludes_site YN6 sys_allowed b&&rel_check r a|seq_second::r,Seq a b=>negb(YN6 p) &&excludes_site YN6 sys_allowed a&&rel_check r b|declaration_tail::r,Dec _ _ _ b=>negb(YN6 p) &&rel_check r b|binding_tail::r,DecCall _ _ f _ b=>negb(YN6 p) &&sys_allowed f&&rel_check r b|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F)q,rel_check ds p=true ->code s=Yi ->reached p s q w ->YN6 q=true ->follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a&t&Step&More)];[split;reflexivity|exfalso].
pose proof(YfB _ _ _ _ C Step)as Ct.
inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a&t&Step&More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];repeat match type of Chk with(_&&_)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;apply negb_true_iff in Chk;congruence. }
pose proof(YfB _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;repeat match goal with H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[?H1 ?H2]end;inversion Step;subst;try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _|- _=>pose proof(YaU _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route YN6(Yh guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\ route_distinct sys_route_edges(Yh guestFn_process_unchecked_system_transaction)=true/\YN6 YhS=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yed7 {F}(sys w1 w2:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhS w1 ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhS w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk&Dst&Mk).
exact(Yed6 _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QLe.
Module QNp.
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
Import QG QbH QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbL QpL QjY QsJ QsR QdV.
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
Import QbL QU QdV QaX QbH.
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
Import QG QbH QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbL QpL QjY QsJ QsR.
Import extra.
Import asm.
Import QdV QjY Qc4.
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
Import QG QbH QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import QbL QpL QjY QsJ QsR QdV.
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
Import QG QbH QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab.
Import alignment.
Import extra.
Import asm.
Import QpL.
Import alist.
Import QLe.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
  Lemma Yed8 {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma Yed9 {F} k sh f args q(s u:state 64 F):code s=Yi ->Yrj f q=true ->child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh/\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>rewrite(Yed0 _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::YHt.
Proof. vm_compute;reflexivity. Qed.
  Theorem YedA {F}(sys sc:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhS sc ->exists mid ls rt ev ef,evaluate(Qc4.fresh_tx_call,sys)=(None,mid) /\ QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt/\ evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys Y6U mid/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yl5(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\ follows_route YHt Yl5(set_var(strlit "code")ev(set_locals(locals mid)ef))YhS sc.
Proof.
intros C R;destruct sys_route_checked as(Chk&Dst&Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(Yh guestFn_process_unchecked_system_transaction)with(Seq Qc4.fresh_tx_call Y6U)in Route,Dst,R|-*.
destruct Route as(b1&u1&D1&R1&b2&u2&D2&R2&Rest).
cbn[descend]in D1;injection D1 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(Yed8 _ _ _ _ D0 R1)as Fresh.
change Y6U with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yl5)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as<-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(YfB _ _ _ _ C R1)as Cm.
destruct(Yed9 _ _ _ _ _ _ _ Cm Db R2)as(body&ls&rt&ev&ef&Ent&Run&_& ->).
assert(Eb:body=Yh guestFn_ext_code_of).
{ destruct Ent as(vs&_&L&_);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.
Lemma YedB {F}(x:state 64 F)ls rt:code x=Yi ->QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->exists target,Ya x(strlit "target")target/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs&A&L&_).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfD v(eq_sym Sh))as(w& ->);exists w;split;[exact V|].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
    End QNp.
Module Qb0x.
Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL Qfv QfG Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QNp QLe.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
  End Qb0x.
Module Qb0y.
Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL Qfv QfG Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qbs Qa8.
Import alignment.
Import QbL.
Import QLe QNp Qb0x.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
  End Qb0y.
Module Q9v.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU Qf0 QbP Qaf.
Import Parameters.
Import QaW QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import extra.
Import option.
Import list.
Import QcC.
Import QfG.
Import Qn0 QdV Q5N.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem YedC {F}(start x:state 64 F)msg:code start=Yi ->reached QG.entry_call start root_open x ->Ya x(strlit "msg")msg ->exists en,reached QG.entry_call start Yco en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Yco en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A&B&D&G).
destruct(YkT _ _ _ _ _ A C Site eq_refl)as(s1&At1&E1).
destruct(YkT _ _ _ _ _ B C At1 eq_refl)as(s2&At2&E2).
destruct(YkT _ _ _ _ _ D C At2 eq_refl)as(s3&At3&E3).
destruct(YkT _ _ _ _ _ G C At3 eq_refl)as(en&At&E).
assert(Path:reached Yco en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbQu YbQs)en YbQs s3)in E.
inversion E;subst;match goal with R:evaluate(YbQu,_)=(None,_) |- _=>apply YbQy in R;subst end.
unfold YbQs in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQr in E2;inversion E2;subst;unfold YbQq in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem YedD {F} mark fn body arg sites(start en:state 64 F):YbSL mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->exists p s m,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Ygi _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbSH in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUM fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfD v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Q9v.
Module Qb0z.
Import Qbs QaC.
Import QaH.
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
Import Qbl QaT Qee.
Import lemmas.
Import Qab.
Import Qbh Qau Qa0.
Import alignment.
Import QcP QbG Qcq.
Import QpL Qfv QfG.
Import extra.
Import option.
Import Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qc4.
Import QjO.
Import QIY QI4.
Import QLe QNp.
Import Qas.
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
Import Qbl QaT Qee.
Import lemmas.
Import Qab Qbh Qau Qa0 QbG QcP QjO.
Import alignment.
Import QIY.
Import Qc4 QI4 Qas QbG Qcq QLe QNp.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
  Definition YedE {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=exists hp items,Yn s hp/\List.Forall2(YaV s bs)(block_rows++[YaJ])items/\ Yd6 s hp(YbC bs pl rows n log bo arr region hp)items/\List.NoDup(map Yq items) /\ forall b len,YbC bs pl rows n log bo arr region hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem YedF {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YedE s bs pl rows n bo arr log region ->exists hp stop old fresh,Yn s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ List.Forall2(YaV t bs)(block_rows++[YaJ])old/\List.Forall2(YaV t hp)tx_rows fresh/\ List.NoDup(map Yq(old++fresh)) /\Yd6 t stop(YdF(YbC bs pl rows n log bo arr region hp)hp)(old++fresh) /\ w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall b len,YdF(YbC bs pl rows n log bo arr region hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&old&H&Bind&Group&Unique&Bounds).
destruct(Ytx start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPK start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(Yclk t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(Ycxy s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(Ycxo s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(Ycxs s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem YedG {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YedE s bs pl rows n bo arr log region ->exists tx,Ya3 t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(YedF start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)as(tx&hp&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
  End Qb0z.
Module Qb10.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QbY Qab Qiz Qas QaM QHm.
Import extra.
Import Qxb QEm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Prefix.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Ylv bo arr pl rows n bs cells s).
End Prefix.
End Qb10.
Module Qkp.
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
Import QJ QY QaM.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qkp.
Module Qb11.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QbY Qab Qoy Qiz Qas QaM Qa5 QHm.
Import extra.
Import Qaj QbD Qxb QEm Qbs QaH.
Import Qc7 ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import Qhf Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qn4 Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qb0y.
Import Qb0z.
Import Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import QaYk.
Import Qb10 QEm Qbc Qdu QDK.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YedH:=map strlit["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition YedI f:=existsb(fun k=>bool_decide(f=k))YedH.
Example prefix_readers_checked:forallb(arithmetic_reader 8)YedH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YedJ {F}:@read_env F YedI.
Proof.
intros f R;apply(Yb3 8);unfold YedI in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition YedK f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition YedL(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only YedI p||YedL p.
Definition prefix_callee f:=YedI f||YedK f.
Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=if mark p then[]else match p with|Seq a b=>inl a::spine_pieces mark b|Dec _ _ _ b=>spine_pieces mark b|DecCall _ _ _ _ q=>inr p::spine_pieces mark q|_=>[]end.
Definition YedM leaf callee(x:prog 64+prog 64):=match x with|inl a=>Ye8 leaf callee a|inr(DecCall _ _ f _ _)=>callee f|inr _=>true end.
Definition YedN leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a|inr q=>[q]end.
Definition YedO leaf mark p:=flat_map(YedN leaf)(spine_pieces mark p).
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem YedP p:forallb(YedM leaf callee)(spine_pieces mark p)=true -> (forall q,List.In q(YedO leaf mark p) ->leaf q=true ->Yej root start P q) -> (forall q f args,List.In q(YedO leaf mark p) ->callee f=true ->YN q f args ->YcR root start P q f args) ->spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold YedO in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map YedM YedN]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A&B);split.
+apply(YbQM root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A&B);split.
+apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.
Section Ordinary.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>Ylv bo arr pl rows n bs cells s).
Definition YedQ(s:state 64 F):=inv s/\mapped s/\be s=be start.
  Definition YedR(s:state 64 F):=exists t,Yx t=Yx s/\YedQ t.
Local Abbreviation sites:=(YedO prefix_leaf YnP(Ydn false)).
  End Ordinary.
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
Import QG QJ QN QT QQ QbY Qcc Qpd QZ Qae Qad Qav Qab Qoy Qiz Qas QaM Qa5 QHm.
Import extra.
Import QaU Qxb QEm Qbs QaH.
Import Qag Qc7 QaS ProtectedGlobal.
Import QaX QaT.
Import lemmas.
Import Qhf QcJ Qau Qfw Qa8 QbL Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import Qzx QTP Qgv.
Import ffi.
Import QaRL.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qb0y.
Import Qb0z Qdu Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import Qzx QG0 Qda Qbr QaS.
Import Qb11 QEm QaY3 Qaga Qav QcJ Qpd Qcc Qag ProtectedGlobal.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YedS {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbT s bo arr pl rows n bs cell ->Yl s bo 64=panSem.Word idx ->YKf s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycxf _ _ _ _ J).
Qed.
Lemma YedT {F}(s:state 64 F)bo arr idx:YKf s bo arr idx ->Yl s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
  Definition YedU f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "htab_new").
Definition YedV:=map strlit["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition YedW f:=existsb(fun k=>bool_decide(f=k))(YedV++[strlit "trap_with"]).
Example checked_factory_family:forallb(YaF(YdTu(strlit "EvmErr"))YedW)(functions guestAst)=true/\ forallb YedW YedV=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YedX(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k YedU)(functions guestAst) &&keeps_key k YedU b)Yhh.
Example keys_alloc:YedX(Yh guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_htab:YedX(Yh guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_te:YedX(Yh guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:YedX(Yh guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
  Definition YedY:=fold_left YqW(map strlit["memzero";"te_new";"msg_new"])YctK.
Lemma YedZ {F} low:@YsZ(YaK low)F YedY.
Proof. exact(Ypn YqW(@YsZ(YaK low)F)(@YDr _(YsV low)F)_ YctK(YctL low)). Qed.
Definition Yeda(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition Yedb(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
Lemma Yedc {F}(env:bool)(s t:state 64 F)ret:code s=Yi ->evaluate(Yedb env,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\(w2n m<=w2n Yy ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[Yedb]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(YbwK s t ret C Run)as(m&P&_&Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma Yedd {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f YedV ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeP _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdTw _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Section Factories.
Context {F:Type}.
Variables(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>Ylv bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(YedR start bo arr pl rows n bs cells).
Definition Yede f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "htab_new") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
  Local Abbreviation sites:=(YedO prefix_leaf YnP(Ydn false)).
  End Factories.
End Qb12.
Module QOy.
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
Import QN QT QJ QQ Qad Qae QaT QaL Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qaa QZ Qat QaZG QaZF Qc7 Qpd Qhi.
  Theorem Yedf {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YKf s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->let slot:=(arr+idx*n2w 16)%w in exists next,globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ w2n hp+8<=w2n next<=w2n Yy/\ memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w/\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M Hp(oldhp&buf&bs&tab&H&Sk&Lo&Sp& (Bo&BoEnd& (old&Ptr&Fit&Hi) &Flds) &Rows)Ix Run slot.
unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
rewrite Hp in Ptr;injection Ptr as<-.
destruct(Flds 56 arr(or_introl eq_refl))as(_&A).
destruct(Flds 64 idx(or_intror(or_introl eq_refl)))as(_&K).
destruct(YcxW s t rv Run)as(len&Len).
destruct(YcxL s t hp len rv M Hp Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yao s bo off w ->Yao pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact W|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yo;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(YcxP pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.
Import QcJ QaZI.
Lemma Yedg {F}(s t:state 64 F)bo arr idx rv:mapped s ->YFx s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YFx t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap& (B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(YcxW s t rv Run)as(len&Len).
destruct(YcxR s t hp bo arr idx bs tab(journal_output_regions key log bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) (or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Rows Run)as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first[split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
Import QaP.
Lemma Yedh {F}(s t:state 64 F)hp bo arr idx rv:mapped s ->Yn s hp ->YKf s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->forall b len,w2n b+len<=w2n hp ->YU b len bo 72 ->YU b len arr 128 ->forall a,YC b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(Yedf s t hp bo arr idx rv M H Output Ix Run)as(next&G&Span&Count&Keep).
destruct Output as(h&buf&bs&tab&Old&Sk&Lo&Gap& (B&BoEnd&top&Fields) &Rows).
destruct top as(q&Q&Fit&Hi).
unfold Yn in H,Old;rewrite H in Old,Q;injection Q as<-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold YU in Out,Arr;unfold YC in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.
Import Qau QbO QdQ.
Lemma Yedi {F}(s t:state 64 F)hp bo arr idx rv owns items:mapped s ->Yn s hp ->YKf s bo arr idx ->w2n idx<8 ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Yd6 s hp owns items ->owns bo 72 ->owns arr 128 ->exists next,Yn t next/\w2n hp<=w2n next<=w2n Yy/\Yd6 t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(Yedf s t hp bo arr idx rv M H Out Ix Run)as(next&G&Span&Count&Frame).
exists next;split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yyc s t hp next owns items Group ltac:(lia)D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready&Apart).
destruct(Ydo s hp q b len Ready Seg)as(_&End).
apply(Yedh s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold YU in*;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold YU in*;tauto.
Qed.
End QOy.
Module QTR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhY QoN Qpv QbG QdB Qbh QcA Qcy Qaa Qau QbO Qa8 QaP Qab Qae Qbl QaT Qat QZ.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QOy Qhi QcJ QQ QT QZ Qaa.
Local Lemma Yedj {F}(s t:state 64 F)bs(hp:word64)items:w2n bs+80<=w2n hp ->memaddrs t=memaddrs s -> (forall a,YC bs 80 a ->memory t a=memory s a) ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->List.Forall2(YaV t bs)(block_rows++[YaJ])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[YaJ])in*.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows YaJ List.app List.In]in H.
repeat destruct H as[<-|H];try(vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((Dom&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold Yl in*;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.
Theorem Yedk {F}(s t:state 64 F)bs pl rows n bo arr idx rv:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YFx s bo arr idx ->w2n idx<8 ->YIA s bs pl rows n bo arr ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YIA t bs pl rows n bo arr/\ forall hp top segments records zones,Yn s hp ->Yn t top ->Y5h s hp bs segments records zones ->Y5h t top bs segments records zones.
Proof.
intros M Bs J Ix(hp&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Run.
pose proof(Ycxf _ _ _ _ J)as Out.
destruct(J)as(old&key&l&bs0&tab&Old&Sk&L&Cap&Low&Before&End&Gap&Fields&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Read as(Bs0&Tab&Sp&Head&TabEnd&Away&Contents);rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yedh s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(Yedf s t hp bo arr idx rv M H Out Ix Run)as(top&Gl&Grow&Count&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(BoR:YEp bs pl rows n log bo arr buf bo 72)by(unfold YEp,YbC,journal_output_regions,YL8;auto 12).
assert(ArrR:YEp bs pl rows n log bo arr buf arr 128)by(unfold YEp,YbC,journal_output_regions,YL8;auto 12).
destruct(Yedi s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)as(next&Next&Span&NewGroup).
unfold Yn in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as<-.
assert(Header:forall a,YC bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72(or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YU in*;tauto.
- specialize(Away arr 128(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold YU in*;tauto. }
assert(ReadyTop:YaD t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl D B _).
intros b len a Seg Cell.
destruct(Ydo s hp r b len(conj Base(conj W(conj Wide Content)))Seg)as(Begin&Bound).
apply(Keep b len Bound);[unfold YU;right;lia|unfold YU;right;lia|exact Cell].
}
assert(Binding:List.Forall2(YaV t bs)(block_rows++[YaJ])items)by(exact(Yedj s t bs hp items ltac:(lia)D Header Rows)).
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
-- right;pose proof(Ydo s hp r c k Ready Segment)as(_&Bound);lia.
-- exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros h z segments records zones Old Top(Peers&IndexView).
unfold Yn in Old,Top;rewrite H in Old;injection Old as<-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as<-.
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yvv t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q.
assert(q=r).
{ apply(Ya9 t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End QTR.
Module Q1J.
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
Import Qam Qde Qbb QagY QaP Qgn.
Open Scope N_scope.
Lemma Yedl {F}(s t:state 64 F)bo off name r:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->evaluate(accumulate off name,s)=(r,t) ->globals t=globals s/\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[Ybb(strlit "bo")off;Var Local name]:exp 64)in*.
pose proof(YdJ s(strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;auto].
destruct(Yxx s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _<-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Q1J.
Module Qb13.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA QQ QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG Qs8 QPB Qpd QD9 QeB Qat Qmf.
Lemma Yedm {F}(s t:state 64 F)off v bo arr idx: (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->Ya s(strlit "offset")off ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->YKf s bo arr idx ->YKf t bo arr idx.
Proof.
intros Before O Run(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
pose proof Rows as(B&Slot&Floor&TabGap&Fit&Sep&Shape).
pose proof(Sep bo 72(or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold YU in Apart.
pose proof(Ycuk s t bs off tab v B O ltac:(lia)Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp,buf,bs,tab;split;[unfold Yn;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (old&Pr&Span&Hi) &V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply Yo;pose proof(w2n_lt old);lia).
unfold Yl;rewrite(proj2(Ycuk s t bs off _ v B O ltac:(rewrite Addr;lia)Run));exact W.
- apply(Ycuc s t hp bs tab _ Rows ltac:(now rewrite G)Dom Byte).
intros a Room _;exact(proj2(Ycuk s t bs off a v B O Room Run)).
Qed.
Lemma Yedn {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(YrC,s)=(None,t) ->YKf s bo arr idx ->YKf t bo arr idx.
Proof.
intros Before M Run S;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Ye6C z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(Yedm en z(n2w 1)val bo arr idx);[exact Before|unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(Ye6C s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qb13.
Module QwX.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG Qmf Qb13 Qpd QeB Qcc QcJ QZ.
Lemma YPw {F}(s:state 64 F)bo arr pl rows n bs cell idx:YbT s bo arr pl rows n bs cell ->Yl s bo 64=panSem.Word idx ->YKf s bo arr idx.
Proof.
intros(_& (j&J) &_)Value.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Value in W;injection W as<-;exact(Ycxf _ _ _ _ J).
Qed.
Lemma Yedo {F}(s:state 64 F)bo arr idx:YKf s bo arr idx ->Yl s bo 64=panSem.Word idx.
Proof.
intros(h&buf&hdr&tab&_&_&_&_& (_&_&_&Fields) &_).
exact(proj2(proj2(Fields 64 idx(or_intror(or_introl eq_refl))))).
Qed.
End QwX.
Module Q2t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhY QoN Qpv QdB Qbh QcA Qcy Qb2 Qau QbO QdQ Qa8 QaP Qab Qae Qbl QaT Qat.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import QTR Qbb.
Theorem Yedp {F}(s t:state 64 F)bs pl rows n bo arr hp top:Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YC bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yd6 s hp(YEp bs pl rows n log bo arr buf)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq q)) ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YIA s bs pl rows n bo arr ->YIA t bs pl rows n bo arr/\forall parts records zones,Y5h s hp bs parts records zones ->Y5h t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix(h&log&buf&items&r&H&Log&Buf&Align&Arr&Fit&Rows&Group&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Next:Yd6 t top(YEp bs pl rows n log bo arr buf)items).
{ apply(Yyc s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy&Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:YaD t top r).
{ destruct Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r)_ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index(conj Base(conj W(conj Wide Content)))b len Seg a Cell). }
assert(Binding:List.Forall2(YaV t bs)(block_rows++[YaJ])items)by(exact(QTR.Yedj s t bs hp items ltac:(lia)D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+intros b len Seen;specialize(Bounds b len Seen);lia.
+split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
*exact(Apart b len c k(or_introl Prefix)Segment).
*right;pose proof(Ydo s hp r c k Ready Segment)as(_&Bound);lia.
*exact(Apart b len c k(or_intror(or_intror Peer))Segment).
- intros parts records zones(Peers&IndexView).
split.
+intros other B' R' q In.
assert(other=items)by(exact(Yvv t top top bs _ other items B' Binding R' (fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows(fun item InItem=>proj1(proj1 Group item InItem))q In).
+intros q Name Q;assert(q=r).
{ apply(Ya9 t top top q r(YaQ t top q Q) (YaQ t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Q2t.
Module Q2u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhY QoN Qpv QbG QdB QcA Qcy Qb2 Qau QbO Qa8 QaP Qab Qae QaT Qat.
Open Scope N_scope.
Import panLang.
Import Ast.
Import QT.
Import Qbb.
Import Q2t.
Theorem Yedq {F}(s t:state 64 F)bs pl rows n bo arr hp top low:Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YIA s bs pl rows n bo arr ->YIA t bs pl rows n bo arr/\forall parts records zones,Y5h s hp bs parts records zones ->Y5h t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(Yedp s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a[L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:YEp bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))by(unfold YEp,YbC;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_&Sep).
pose proof(Ydo s hp q b len Rdy Seg)as(Min&Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep(n2w 88)(w2n bs+80-88)b len Front Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h&log&buf&items&r&H&_&_&_&_&_&_&_&_&_&Key&_&Order&R&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(q=r)by(apply(Ya9 s hp hp q r(YaQ s hp q Ready) (YaQ s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(Ydo s hp r b len Ready Seg)as(Begin&Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Q2u.
Module Q2B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel Qeu QoN Qq7 QJ Qae Qaa Qab QQ QT Qad Qmu.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import Qmu Q2t QbO Qa8 Qau Qpv QaT Qbh Qbl QeN Qb2.
Lemma Yedr {F}(s t:state 64 F)hp top bs tab owns:Yzf s hp bs tab owns ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w -> (forall a,YaD s hp(Ynm tab a) ->forall b len,YV(Ynm tab a)b len ->forall x,YC b len x ->memory t x=memory s x) ->Yzf t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(Yclc s hp bs tab owns R)as(a&Ready&Apart).
destruct Ready as(Base&Width&Wide&Content).
assert(New:YaD t top(Ynm tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf8 s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content)))b len Seg x In). }
destruct R as(Bs& (D&W) &Floor&Gap&Fit&Sep&_).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(Ycld t top tab a owns New Apart).
Qed.
Theorem Yeds {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) -> (forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,YC bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yd6 s hp(YEp bs pl rows n log bo arr buf)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq q)) ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall tab,Yl s bs 72=Word tab ->forall a,YaD s hp(Ynm tab a) ->forall b len,YV(Ynm tab a)b len ->forall x,YC b len x ->memory t x=memory s x) -> (forall dir parts records zones floor,YcW s hp dir parts records zones ->Y5h s hp bs parts records zones ->Yw3 dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcL parts records zones cell 8 ->forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys(Payload& (idx&Journal) &Index&h&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
pose proof(proj1 Dir)as Old;unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yhh;cbn[List.In];tauto.
destruct(Yedp s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yl;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yl;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(Yedr s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yp8 s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q2B.
Module QBs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 Qel Qeu QoN Qq7 QJ Qae Qaa Qab QQ QT Qad.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import QbO Qa8 Qau Qpv QaT Qbh Qbl QeN Qb2 Q2B Qeu.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell:word 64 ->Prop:= |read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell(pl+n2w off)%w|read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell(bo+n2w off)%w|read_block a:YC bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a|read_table tab b len a:YaD s hp tab ->YV tab b len ->YC b len a -> ((exists log buf items,Yd6 s hp(YEp bs pl rows n log bo arr buf)items/\ List.Forall2(YaV s bs)(block_rows++[YaJ])items/\List.In tab items) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq tab)) \/exists dir arrays,Yl s bs 72=Word dir/\tab=Ynm dir arrays) ->catalog_read_word s hp bs pl rows n bo arr cell a|read_directory dir parts records zones floor b len a:YcW s hp dir parts records zones ->Y5h s hp bs parts records zones ->Yw3 dir records zones floor ->w2n arr+128<=floor<=w2n hp ->YcL parts records zones cell 8 ->YeK s hp dir parts records zones b len ->YC b len a ->catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem Yedt {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(Yeds s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma Yedu {F}(s:state 64 F)hp bs pl rows n bo arr cell:Yn s hp ->YbT s bo arr pl rows n bs cell ->forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp((Bs&PlLo&PlEnd&_) & (idx&h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read) &_).
unfold Yn in Old;rewrite Hp in Old;injection Old as<-.
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
destruct Out as(_&_& (q&Ptr&Fit&_) &_);unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold YC in C;lia.
- destruct(Ydo s hp r b len Ready S);unfold YC in C;lia.
- pose proof(Yn1 s hp dir parts records zones Cat b len Piece);unfold YC in C;lia.
Qed.
End QBs.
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
Import QG QJ QN QT QQ Qak QbY Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5 QHm Qbo.
Import extra.
Import Qaj Qxb QEm Qbs QaH.
Import Qag Qc7 ProtectedGlobal.
Import Qg4 QaX QaT.
Import lemmas.
Import Qhf Qau Qfw Qa8 QbL QsR Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP QavS Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qb0y.
Import Qb0z.
Import Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import QaYk QaNR Qb11 Qb12 QEm QBs QaY3 QatE Qag Qcc Qbo QaM Qb10 Qdu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section Frozen.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>Ylv bo arr pl rows n bs cells s).
Definition Yedv(t:state 64 F):=mapped t/\be t=be m/\(exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) /\ (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\ (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,Yx x=Yx t/\Yedv x.
Lemma frozen_same s t:Yx t=Yx s ->frozen s ->frozen t.
Proof. intros E(x&Ex&Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:Yj t=Yj s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold Yx;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma YEY t:mapped t ->be t=be m ->frozen t ->Yedv t.
Proof.
intros Mt Bt(x&E& (Mx&Bx& (top&Top&Span) &Reads&Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma YJf t:Yedv t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.
Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:Yn m h0.
Lemma Yedw t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(YEY t Mt Bt Ft)as(_&_& (top&Top&Lo&Hi) &Reads&Keys).
destruct Im as(Out&All);destruct Cells as(c0&C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->YbT t bo arr pl rows n bs c).
{ intros c Hc;apply(Yedt m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt); [exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(YedS t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold Yl;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(YedT m bo arr _ Out).
Qed.
Lemma Yedx c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(Yedu m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.
  Lemma Yedy u t hu:Yedv u ->Yn u hu ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) -> (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->Yedv t.
Proof.
intros(_&_& (top&Top&Lo&_) &Reads&Keys)Hu Mt Bt(top' &Top' &Lo' &Hi')Low K.
unfold Yn in Top,Hu;rewrite Hu in Top;injection Top as<-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Yedx c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
  Lemma Yedz u t:Yedv u ->mapped t ->be t=be m ->globals t=globals u -> (forall a,w2n a<w2n h0 ->memory t a=memory u a) ->Yedv t.
Proof.
intros(_&_& (top&Top&Span) &Reads&Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold Yn;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(Yedx c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.
  Lemma Yee0 {F}(u t:state 64 F)f args b ls rt ret hu:Yede f=true ->mapped u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yn u hu ->w2n hu<=w2n Yy -> (exists top,Yn t top/\w2n hu<=w2n top<=w2n Yy) /\ (forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\ (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold Yede in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs&_&L&_).
assert(Body:exists g,(exists ps sh,FLOOKUP Yi f=Some(ps,(Yh g,sh))) /\YedX(Yh g)=true/\ (f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=YPp k) /\ (f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=Yeda env/\Yh g=Yedb env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g& (ps&sh&Fn) &Kg&Blk&Ctor).
assert(Eb:b=Yh g)by exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 Yhh ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold YedX in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);apply Bool.andb_true_iff in Kg as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(YctM k u t args b ls rt ret(w2n hu)(Y80(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(YctM k u t args b ls rt ret(w2n hu)(Y80(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl&_);exact Fl.
+destruct(Ctor Fc)as(env& -> &_).
assert(Floor:YedY(Yeda env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(YedZ(w2n hu)(Yeda env)Floor vs b ls rt L'(dec_clock u)t ret Mu(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+destruct(Blk(or_introl Fa))as(k& ->).
destruct(YctM k u t args b ls rt ret(w2n hu)(Y80(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Blk(or_intror Fa))as(k& ->).
destruct(YctM k u t args b ls rt ret(w2n hu)(Y80(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_&Kept).
intros a Lo;exact(Kept a Lo).
+destruct(Ctor Fc)as(env&_&Eg);rewrite Eb,Eg in Run.
destruct(Yedc env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p&P&Keep).
assert(Hs:Yn(set_locals ls(dec_clock u))hu)by exact H.
unfold Yn in P,Hs;rewrite Hs in P;injection P as<-.
intros a Lo;exact(Keep Limit a Lo).
Qed.
Local Abbreviation full:=(Ydn false).
  Local Abbreviation body:=(before_mark YnP(Ydn false)).
Local Abbreviation sites:=(YedO prefix_leaf YnP body).
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Variable target:prog 64.
End CutSpine.
Section Sites.
Context {F:Type}.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:Ylv bo arr pl rows n bs cells m.
Hypothesis H0:Yn m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Sites.
  End Qb14.
Module Qb15.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf QcV Qak QbY Qae Qad Qav Qab Qoy Qiz Qas QaM Qa5 Qax QHm Qbo.
Import extra.
Import QbD Qxb QEm Qbs QaH Qaa.
Import Qe9 Qc7 Qdo ProtectedGlobal.
Import QaX Qaq QaT.
Import lemmas.
Import Qhf Qau Qfw Qa8 QbL Qfv QfG Qbj Qao.
Import Qem.
Import option.
Import QbZ QaP QavS Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qcf QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qdz Qhl.
Import QfR Qgn Qgb QBa QvO.
Import Qzx QTP Qgv.
Import ffi.
Import QaRL.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qd2 Qb0y.
Import Qb0z.
Import Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import Qb14 Qb11 Qb12 QEm QBs SiteTracker QcV Qdo Qc7 Qe9 Qav Qbo Qdz QrL Qad Qax Qbw QG0 Qzx QbD Qdu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yee1 f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "te_new") ||bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit["te";"m";"al_addrs"].
Definition Yee2(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition Yee3(p:prog 64):=match p with panLang.Store a _=>Yee2 a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition Yee4(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition Yee5(env:list varname)(a:exp 64):=match a with|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env&& (w2n c<=?4096) |Var Local x=>existsb(fun k=>bool_decide(x=k))env|_=>false end.
Lemma Yee6 env(a:exp 64):Yee5 env a=true -> (exists x,a=Var Local x/\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env/\w2n w<=4096).
Proof.
unfold Yee5;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H&Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k&In&E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fr env a&&fr(Yee4 a env)b|If _ a b=>fr env a&&fr env b|While _ b=>fr(Yee4 b env)b|Dec y _ _ b=>fr(drop y env)b|DecCall y _ f _ b=>fr(if Yee1 f then y::drop y env else drop y env)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end|panLang.Store a _=>negb(Yee2 a) ||Yee5 env a|_=>true end.
Definition Yee7 {F} low(env:list varname)(s:state 64 F):=forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n Yy.
Lemma Yee8 {F}(s u:state 64 F)low env pr:Yee7 low env s -> (forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->Yee7 low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I&Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.
  Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=Yi ->Yee1 f=true ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->Yn s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs&_&L&_).
assert(Hs:Yn(set_locals ls(dec_clock s))hp)by exact H.
unfold Yee1 in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(Yeb _ _ _ _ _ _ _ _ YeA L')as(nv&_&Ln& ->).
destruct(YdX(set_locals ls(dec_clock s))u nv val C ltac:(unfold Ya;exact Ln)Run)as(p&P&_&_& -> &_).
unfold Yn in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(Yak _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(Yak _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(YbwK(set_locals ls(dec_clock s))u val C Run)as(p&P& -> &_).
unfold Yn in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.
Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yee1 f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->Yee7 low env s ->lchild p s q u ->exists env',fr env' q=true/\Yee7 low env' u.
Proof.
intros At A O L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yee8 s _ low env _ O);intros k K;apply Yhf;exact(Ys1 x k K)].
- exists env;split;[tauto|exact O].
- exists(Yee4 p env);split;[tauto|apply(Yee8 s u low env _ O)].
intros k K;exact(YeN k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yee4 p env);split;[exact A|apply(Yee8 s _ low env _ O);intros k K;reflexivity].
- exists(Yee4 p env);split;[cbn[fr];unfold Yee4;rewrite filter_idem;exact A|].
apply(Yee8 s u low env _ O);intros k K.
rewrite(YeN k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(Yee8 s _ low env _ O)].
intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
- exists(if Yee1 f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yee7 low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yee8 s _ low env _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(Yee1 f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->Yee7 low env e ->lreach b e q u ->exists env',fr env' q=true/\Yee7 low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Local Abbreviation sites:=(YedO prefix_leaf YnP body).
  Fixpoint Yee9(p:prog 64):bool:=Yee3 p||match p with|Seq a b|If _ a b=>Yee9 a||Yee9 b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Yee9 b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>Yee9 b|_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with|Seq a b|If _ a b=>callees a++callees b|While _ b|Dec _ _ _ b=>callees b|DecCall _ _ f _ b=>f::callees b|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad||existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l)end.
Definition YeeA:=Eval vm_compute in iter 40(map fst(filter(fun d=>Yee9(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f YeeA).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(YaF Yee3 clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(YaF no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeeB(p:prog 64):=match p with DecCall _ _ f _ _=>Yee1 f|_=>false end.
Example tracked_observer_checked:forallb(YaF YeeB Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:YD7 body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Yee2 a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YPl _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YAN no_mark clean clean_calls _ _ _ _(YJ _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _ Cm _ _ Rp)as Cs.
pose proof(YeP Yee3 clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU Yee3 clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk.
cbn[Yee3]in Mk;congruence.
Qed.
Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Yee2 a=true ->exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yee1 f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f args tl s Ls Tf.
destruct(YpQ YeeB body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u body_fresh_checked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yee6 env a Fq)as[(x& -> &In)|(x&w& -> &In&Fc)].
- destruct(Ok _ In)as(p&Lp&Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p&Lp&Lo&Hi).
assert(Off:Yzz x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))by(cbn[Yzz];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(Yaeh x _ _ u p Off Lp)|].
rewrite Yo;[lia|change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.
Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:mapped m ->Ylv bo arr pl rows n bs cells m ->Yee2 a=true ->Yej body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEY bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst&A&Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _<-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
  End Qb15.
Module Qb16.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QB5.
Definition destination_key:=panLang.Load One(message_slot 32).
Local Opaque destination_key.
End Qb16.
Module Qb17.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ QrL.
Definition YeeC(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.
Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with|Seq a b=>destination_fields lo hi a&&destination_fields lo hi b|panLang.Skip=>true|Store a e=>match Yzz(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&YeeC e|_=>false end|_=>false end.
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb Qbv QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Qaag.
Definition recipient_choice:=match Yd1y with Seq _(DecCall _ _ _ _(Seq branch _))=>branch|_=>panLang.Skip end.
Definition recipient_test:=Cmp Equal(panLang.Load One(increment(strlit "tx")(n2w 152)))(Const(n2w 0)):exp 64.
Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qom QaD QF4 Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QXo QeZ Qgc Q9C.
Definition YeeD:=match find_binding(strlit "h")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition YeeE:=match YeeD with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YeeF:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition YeeG:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition YeeH:=discard "keccak256"[YeeF;YeeG;loc "h"].
Definition YeeI:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma YeeJ:YeeD=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YeeE/\ YeeE=Seq YeeH(Seq YeeI(YbVx(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem YeeK {F}(s t:state 64 F)ret st pad h out mark frame:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->Yy8 frame st pad h ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(YeeE,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 YeeJ)in Run.
destruct(YaE YeeH _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaE YeeI _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbVx in Done;destruct(YaE(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(YbwZ s u _ _ _ C Hash)as(len&Len).
pose proof(YbnH s u YeeF YeeG(loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(Yig _ _ _ _ Hash)as Lu;pose proof(Yig _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVq v z mark Cv Mv Release)as(_&Mem&G).
apply YbVy in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbIn u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb19.
Module Qb1A.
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
Import QU QT QN QfL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeeL {F} (s t:state 64 F)dst len ret:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->YbEA s t dst ret.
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
apply(YbEJ entry z dst len ret C);try assumption;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY Qb19 QaCw.
Definition YeeM:=match find_binding(strlit "hl")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition YeeN:=discard "rlp_encode_list_header"[YeeF;loc "payload"].
Example contract_header_shape:YeeM=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq YeeN YeeD).
Proof. reflexivity. Qed.
Lemma YeeO {F}(s t:state 64 F)buf width:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(YeeN,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s YeeF=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold YeeF;cbn[eval extra.OPT_MMAP];rewrite(Ybg _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[YeeF;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yo;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YbgO st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&_&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qb1B.
Module Qb1C.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QeZ Qgc Qb19 Qcr.
Theorem YeeP {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(YeeD,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 YeeJ)in Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,YeA in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdX st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yab h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(YeeK b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaT|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yab h(n2w 32)));lia.
- unfold Yy8,YiA,YnO;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qax Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QeZ Qpo Qnn Qb1B Qb1C Qcr.
Theorem YeeQ {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(YeeM,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbEQ YbER YbES(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbFF entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaE YeeN _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(YeeO b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaT)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(Yig _ _ _ _ Store)as Loc.
apply(YeeP u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yn;rewrite Gu;exact Hp.
- exact Fit.
- unfold Yb6;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(YbCJ frame buf(memory b) (memory u)Keep Low).
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX QaO Qa3 Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import QaD Qa1 Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QeZ Qb1B Qcr Qgn Qb1D QZr QZq.
Definition YeeR:=YPh(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition YeeS:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)])YeeM.
Definition YeeT:=Seq YeeR(Seq cursor_advance YeeS).
Definition YeeU:=match find_binding(strlit "w")(Yh guestFn_compute_contract_address)with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:YeeU=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance YeeT).
Proof. reflexivity. Qed.
Theorem YeeV {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(YeeT,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaE YeeR _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaE cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(Y1p(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq YeeR cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEp s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yxx _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(YeeQ b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yn u h);unfold Yn;rewrite G;exact Hp.
- change(Yb6 u st pad frontier);unfold Yb6;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "buf") (Y1p(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaT.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "out") (Y1p(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybf(strlit "mark") (Y1p(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(YbCJ frame buf(memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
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
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QaO Qa3 Qax Qa6 Qad Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QeZ Qcr QZr QZq Qb1E QQj.
Theorem YeeW {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yi ->Yn s h ->w2n h<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(YeeU,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yo;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEo entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaE cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbF9 s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yo;lia).
apply(YeeV u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yn;rewrite Glob;exact Hp.
- unfold Yb6;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybf(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybf(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybf(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(YbCJ frame buf(memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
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
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import Qeb QfL Qa1 Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QeZ Qcr Qb1F.
Theorem YeeX {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->YiA(cells frame)(YnO(w2n out)20) ->holds frame(memory s) ->evaluate(Yh guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yn t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx L0)as ->.
destruct(Yml(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybc _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yi),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdX a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yn s base)in At;unfold Yn in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yab hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaT.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybg _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(YeeW u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yn;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb6;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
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
End Qb1G.
Module Q8c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qac Qaf QcV Qak QbY Qcc Qae Qad Qav Qab Qoy Qiz Qas QaM Qa5 QHm Qbo.
Import extra.
Import QaU QbD Qxb QEm Qbs QaH.
Import Qag Qc7 Qdo ProtectedGlobal.
Import QaY QaX Qaq QaT.
Import lemmas.
Import Qan Qhf Qau Qfw Qa8 QbL Qfv QfG Qbj Qao.
Import Qem.
Import option.
Import QbZ QaP QavS Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qcf QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qd2 Qb0y.
Import Qb0z.
Import Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import Qb14 Qb15 Qb11 Qb12 QEm QBs SiteTracker QcV Qdo Qc7 Qav Qbo Qad QbD Qdu Qag Qaga QatE QaP QeZ Qgc QCX Qcr Qb1G Qrl Qbb Qan QaY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeeY(e:exp 64):option varname:=match e with|Var Local x=>Some x|Op asm.Add(Var Local x::_)=>Some x|_=>None end.
Definition Y9Y(f:funname)(args:list(exp 64)):option varname:=if bool_decide(f=strlit "memcpy")then match args with d::_=>YeeY d|_=>None end else if bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")then match args with[_;_;d]=>YeeY d|_=>None end else None.
Definition call_names:=map strlit["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match Y9Y f args with|Some x=>negb(memb x call_names) ||memb x env|None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with|Seq a b=>fw env a&&fw(Yee4 a env)b|If _ a b=>fw env a&&fw env b|While _ b=>fw(Yee4 b env)b|Dec y _ _ b=>fw(drop y env)b|DecCall y _ f args b=>dest_ok env f args&&fw(if Yee1 f then y::drop y env else drop y env)b|panLang.Call o f args=>dest_ok env f args&&match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end|_=>true end.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with|panLang.Call _ f args|DecCall _ _ f args _=>match Y9Y f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p||match p with|Seq a b|If _ a b=>has_call_mark a||has_call_mark b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_call_mark b|_=>false end.
Definition YeeZ:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition Y7o f:=negb(memb f YeeZ).
Example call_clean_marks:forallb(YaF call_mark Y7o)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(YaF no_mark Y7o)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Y7o body=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yeea:=map strlit["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l))end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::Yeea).
Definition Yeeb f:=memb f writer_family.
Example writer_family_closed:forallb(YaF(YdTu(strlit "EvmErr"))Yeeb)(functions guestAst)=true/\ forallb Yeeb Yeea=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yeec(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qag.entry_ok k allow)(functions guestAst) &&keeps_key k allow b)keys.
Definition Yeed:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"memcpy";"keccak256"]).
Definition Yeee f:=memb f Yeed.
Example memcpy_keys:Yeec Yeee(strlit "heap_ptr"::Yhh)(Yh guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:Yeec Yeee(strlit "heap_ptr"::Yhh)(Yh guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:Yeec Yeeb Yhh(Yh guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yeef f:=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qag.entry_ok k Yeef)(functions guestAst) &&keeps_key k Yeef body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yeeg {F}(s t:state 64 F)f args b ls rt r:code s=Yi ->List.In f Yeea ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed&Roots).
pose proof(proj1(forallb_forall _ _)Roots f In)as Member.
pose proof(YeP _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(YdTw _ _ Closed(b,set_locals ls(dec_clock s))C Good err t Run).
Qed.
Lemma Yeeh {F}(u z:state 64 F)args b ls rt r low:code u=Yi ->QJ.entry_call u(strlit "memcpy")args b ls rt -> (forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->low<=w2n dv/\w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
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
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YX7 en z dv(w2n nv)r ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.
Lemma Yeei {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "keccak256")args b ls rt ->FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 -> (forall a,R a ->w2n st+200<=w2n a/\w2n pad+136<=w2n a) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+32<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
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
set(frame:=Y80 R(memory u)).
assert(Perm:Yy8 frame st pad ov).
{ unfold Yy8,YnO;cbn[cells frame Y80].
split;[|split];intros a Ra(Hi&Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YbnG en z st pad ov(w2n nv)r Cu Kst Kpd ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity) (w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.
Lemma Yeej {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=Yi ->QJ.entry_call u(strlit "compute_contract_address")args b ls rt ->Yb6 u st pad YG ->Yn u hp ->w2n hp<=w2n Yy -> (forall a,R a ->w2n YG<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) -> (forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->w2n o+20<=dimword 64/\forall a,R a ->w2n a+8<=w2n o) ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\Yn z hp.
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
set(frame:=Y80 R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YeeX en z hp ov st pad YG r frame Cu Hp Fit Layout ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low ltac:(intros a Ra(Hi&Lo);pose proof(Out a Ra);unfold YnO in*;lia)(fun a _=>eq_refl)Run)as(Kept&Hz)end.
exact(conj Kept Hz).
Qed.
  Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->Yee1 f=true ->exists hp,Yn s hp/\low<=w2n hp<=w2n Yy.
Lemma Yeek env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->Yee7 low env s ->lchild p s q u ->exists env',fw env' q=true/\Yee7 low env' u.
Proof.
intros At A O L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(Yee8 s _ low env _ O);intros k K;apply Yhf;exact(Ys1 x k K)].
- exists env;split;[tauto|exact O].
- exists(Yee4 p env);split;[tauto|apply(Yee8 s u low env _ O)].
intros k K;exact(YeN k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(Yee4 p env);split;[exact A|apply(Yee8 s _ low env _ O);intros k K;reflexivity].
- exists(Yee4 p env);split;[cbn[fw];unfold Yee4;rewrite filter_idem;exact A|].
apply(Yee8 s u low env _ O);intros k K.
rewrite(YeN k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(drop key env);split;[exact A|apply(Yee8 s _ low env _ O)].
intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
- destruct A as(_&A);exists(if Yee1 f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:Yee7 low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(Yee8 s _ low env _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(Yee1 f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp&Hp&Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in*.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem Yeel env q(u:state 64 F):fw env b=true ->Yee7 low env e ->lreach b e q u ->exists env',fw env' q=true/\Yee7 low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(Yeek env' p s q u R A' O' L).
Qed.
End WriterTracker.
Local Abbreviation sites:=(YedO prefix_leaf YnP body).
Definition Yeem(args:list(exp 64)):=match args with d::_=>match YeeY d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with[_;_;Var Local x]=>memb x call_names|_=>false end.
Definition Yeen(q:prog 64):=match q with|panLang.Call _ f args|DecCall _ _ f args _=> (negb(bool_decide(f=strlit "memcpy")) ||Yeem args) && (negb(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address")) ||out_shape args) |_=>true end.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YPl _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y7o p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YAN no_mark Y7o call_clean_calls _ _ _ _(YJ _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Y7o f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _ Cm _ _ Rp)as Cs.
pose proof(YeP call_mark Y7o call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU call_mark Y7o call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma writer_dest_fresh q f args u x:reached body m q u ->YN q f args ->Y9Y f args=Some x ->memb x call_names=true ->exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yy.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yee1 f=true ->exists hp,Yn s hp/\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(YpQ YeeB body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yeel body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.
Variables(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:Ylv bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma Yeeo u t:Yedv bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m -> (exists top,Yn t top/\w2n h0<=w2n top<=w2n Yy) ->(forall a,R a ->memory t a=memory u a) -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->Yedv bo arr pl rows n bs cells m h0 t.
Proof.
intros(_&_&_&Reads&Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
Lemma Yeep(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=Yi ->Yeec allow keys(Yh g)=true ->evaluate(Yh g,set_locals ls(dec_clock u))=(r,t) ->forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold Yeec in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yap _ _ Cl(Yh g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Hypothesis Im:Ylv bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:Yb6 m st pad YG.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c/\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c&Hc&Rd);exact(Yedx bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YG<=w2n a.
Proof. intros(c&Hc&Rd);exact(Sponge c a Hc Rd). Qed.
  Lemma reached_sponge q u:reached body m q u ->Yb6 u st pad YG.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yai _ _ Cs body m q u(proj1 Mm)Bs At)as(_&Gs).
destruct(Yai _ _ Cp body m q u(proj1 Mm)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,args=d::rest ->YeeY d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Lemma Yeeq q f args:Yeen q=true ->YN q f args -> (f=strlit "memcpy" ->Yeem args=true) /\ (f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Yeen]in A;apply Bool.andb_true_iff in A as(A1&A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.
Lemma frozen_memcpy_site q args:Yeen q=true ->YN q(strlit "memcpy")args ->memcpy_index_ok q args ->YcR body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEY bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yeeg u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yeea map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj1(Yeeq q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yeem in Sh;destruct(YeeY d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:Y9Y(strlit "memcpy")(d::rest)=Some x)by(unfold Y9Y;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(Yeeh u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base&Room&Fit);split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yeep Yeee _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YJf;apply(Yeeo m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
Lemma Yeer(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as<-;cbn in N2;injection N2 as ->;reflexivity.
Qed.
Lemma frozen_keccak_site q args:Yeen q=true ->YN q(strlit "keccak256")args ->YcR body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YEY bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(Yeeg u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yeea map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yeeq q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y9Y(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p&Lx&Lo&Hi).
pose proof(reached_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yeei u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YG)with 2701132496 in Ab;lia)ltac:(intros vs o Av N2;rewrite(Yeer u x a1 a2 p vs o Lx Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&L&_);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(Yeep Yeee _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
apply YJf;apply(Yeeo m h0 bo arr pl rows n bs cells u t Cu).
- exact(YI _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_&_& (top&Top&Span) &_);exists top;split;[unfold Yn;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.
End FrozenWriters.
  End Q8c.
Module Qb1H.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import QaM Qdu Qhl QagY Qoy Qbo Qa5 Qhf QbL.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Definition Yees(high:bool)(q:prog 64):=match high,q with|false,Store _(RField 0(Var Local k)) |true,Store _(RField 1(Var Local k))=>bool_decide(k=strlit "enc") |_,_=>false end.
End Qb1H.
Module QG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qab QT.
Open Scope N_scope.
Import Qat.
Import Qiz.
Import Qa8 Qau Qpv QaT Qbh Qbl Q2B.
Definition Yeet {F}(s:state 64 F)hp bs pl rows n bo arr dst:=forall log buf items,Yd6 s hp(YEp bs pl rows n log bo arr buf)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->forall b len,YV q b len ->~YC b len dst.
End QG2.
Module Qb1I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QaJ QbY Qab Qoy Qiz Qas QaM Qa5 QHm Qbo.
Import extra.
Import Qxb QEm Qbs QaH.
Import Qc7 ProtectedGlobal.
Import Qg4 QaX QaT.
Import lemmas.
Import Qhf Qau Qfw Qa8 QbL QsR Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP QavS Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qb0y.
Import Qb0z.
Import Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import QaYk QaNR Qb14 Qb15 Q8c Qb11 Qb12 QEm QBs QkX Qbo QaM Qdu QaJ Qxb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition Yeeu(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition Yeev p:=YnP p||Yeeu p.
Local Abbreviation full:=(Ydn false).
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Local Abbreviation body_aa:=(before_mark Yeev(Ydn false)).
Local Abbreviation sites_aa:=(YedO prefix_leaf Yeev body_aa).
Example body_aa_cut:body_aa=before_mark Yeev body.
Proof. vm_compute;reflexivity. Qed.
  Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,Yj t=Yj s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem Yeew u p s:caller_path mark target u p s ->reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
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
    Lemma Yeex {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u/\YeE2 Yeev src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark Yeev body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site&Path&Rel);destruct(YeE3 _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma Yeey {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(Yeex m _ u R)as(src&Path& [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(Yeev _);try discriminate E;injection E as -> ->;exact Path.
Qed.
Lemma Yeez {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBD _ _ _ _ Step);lia]. Qed.
    End Qb1I.
Module Qb1J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QQ QaJ QbY Qae Qab Qoy Qiz Qas QaM QHm Qbo.
Import extra.
Import Qxb QEm Qbs QaH.
Import Qc7 ProtectedGlobal.
Import Qg4 QaX Qce QaT.
Import lemmas.
Import Qhf Qau Qfw Qa8 QbL QsR Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QLe QNp.
Import Qb0x.
Import QdB Qq7 Qb0y.
Import Qb0z Qdu Qtb QPa QPO Qoz QBG Qcu QE6 QsL Qkt QU5.
Import Qa4 FrameIterationWork.
Import QaYk QaNR Qb1I Qb14 Qb15 Q8c Qb11 Qb12 QEm QBs Qbo QaM Qce Qa8 QaJ QiP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma Yef0 {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(Ydn false).
Definition Yut:=Eval vm_compute in match first_mark Yeev(Ydn false)with Some p=>p|None=>panLang.Skip end.
Definition YMn:=match Yut with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Example aa_node_shape:Yut=DecCall(strlit "aa")One(strlit "htab_new")(YHS 20 32)YMn.
Proof. vm_compute;reflexivity. Qed.
Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yn m h0.
Hypothesis Im:Ylv bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
End Constructor.
  Lemma Y6u {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(YBD _ _ _ _ Step);lia]. Qed.
Local Abbreviation body_aa:=(before_mark Yeev(Ydn false)).
Local Abbreviation sites_aa:=(YedO prefix_leaf Yeev body_aa).
  End Qb1J.
Module Qb1K.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaW QaM Qa5 QaX QaO Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qbo Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QhC Qac QaP QaY QaZ Qh4 Qaa QU QbB.
Import asm.
Import QaGB QaB QXv Q3m.
Import Q7c Q8D SiteTracker QdO QwC QeL QrD QaW QJt Q8c Qb15 Qb1H QaO Qbe.
Lemma Yef1 {F}(initial s t:state 64 F)keys:Ybx7 initial keys s ->evaluate(Ybwy,s)=(None,t) ->Ybx7 initial keys t.
Proof.
intros(M&Keys& (k&K&R) &W)Run.
destruct(Ybx4 s t keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")Ybwy eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Yef2 {F}(initial s t:state 64 F)keys:Ybx7 initial keys s ->evaluate(YZX,s)=(None,t) ->Ybx7 initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One YbwM(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybx6 Ybwy)(Ybx2(strlit "i"))))),u)=(None,v))in Run.
destruct(YdW _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(YdW _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(YdW _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya2 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Ybx7 initial keys st)by(apply(Ybx8 initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybx9 initial _ d keys E Loop)as Mid.
destruct(YcZ _ _ _ _ Next)as(w&V& ->).
apply(Ybx8 initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb17 by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
Definition copy_site(high:bool):prog 64:=if high then copy_call Ybx0(snd Ybx1)(panLang.Const(n2w 32))else copy_call Ybwz(fst Ybx1)(panLang.Const(n2w 20)).
Definition Yef3(p:prog 64):=match p with|panLang.Call _ f(a::_)=>bool_decide(f=strlit "memcpy") &&match YeeY a with|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma Yef4 {F} p(s u:state 64 F)high:lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites Yef3 p).
Proof. intro P;apply(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma Yef5 {F}(initial s u:state 64 F)keys high:Ybx7 initial keys s ->lreach(While Ybx6 Ybwy)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybx3 keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybx7 initial keys x ->eval x Ybx6=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(Ybwy,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->Ybx7 initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yef1 initial(dec_clock x)y keys A E)|exfalso;exact(YfF Ybwy eq_refl _ _ _ E)]. }
destruct(YdNs _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w& (Mx&Ks& (k&K&Room) &_) &_&_&Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad&_)|[Left|(mid&Put&Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(z&v&Edge&_)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad&_)|[Second|(z&E&Rest)]];[destruct high;discriminate Bad| |].
+destruct(lreach_first _ _ _ _ Second)as[(_& ->)|(z&v&Edge&_)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(Yig _ _ _ _ Put)).
exists k;unfold Ya;rewrite Loc;auto.
+pose proof(Yef4 _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Lemma Yef6 {F}(initial s u:state 64 F)keys high:Ybx7 initial keys s ->lreach(While Ybx5 YZX)s(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybx3 keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,Ybx7 initial keys x ->eval x Ybx5=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(YZX,dec_clock x)=(r,y) -> (r=None \/r=Some panSem.Continue) ->Ybx7 initial keys y).
{ intros x y r w A _ _ _ E[->| ->];[exact(Yef2 initial(dec_clock x)y keys A E)|exfalso;exact(YfF YZX eq_refl _ _ _ E)]. }
destruct(YdNs _ _ _ _ _ _ Init Step At)as[(Bad&_)|(x&w&Ax&_&_&Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2")One YbwM(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybx6 Ybwy)(Ybx2(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(acc&_&D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad&_)|(ns&_&D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad&_)|(j&_&D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad&_)|[Loop|(z&_&Inc)]];[destruct high;discriminate Bad| |].
- eapply(Yef5 initial _ u keys high);[|exact Loop].
apply(Ybx8 initial x _ keys Ax(proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(Yef4 _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.
Import Qoy Qa5 Qb1I Qb11 QEm Qiz Qdo Qae Qsw QnM Qb1J.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Definition cut_key_tail:=before_mark YnP YbxB.
Definition cut_key_fields:=before_mark YnP YQy.
Example copy_binding:exists args,binding_before_sites(Yvu(strlit "al_keys"))Yef3 body=Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Ybx5 YZX)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites Yef3 cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yy ->lreach cut_key_tail en(copy_site high)u ->exists k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybx3 keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(k&V&Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(mid&SetI&After)]];[destruct high;discriminate Bad| |].
{ pose proof(Yef4 _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcZ _ _ _ _ SetI)as(iv&_& ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad&_)|[Loop|(z&_&Tail)]];[destruct high;discriminate Bad| |].
- eapply(Yef6 en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact A]]|split]].
+exists 0;split;[apply Yat;[discriminate|apply YaT]|unfold Ybx3;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia].
+reflexivity.
- pose proof(Yef4 _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->reached body m(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybx3 keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args&B).
destruct(YeYI _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid&Before&Rest).
pose proof(Yaa _ _ _ _(YAH _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(YpQ YeeB body m mid _(w2n h0)tracked_observer_checked(proj1 M)body_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys&Ptr&_&Fit).
destruct(Yl9 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YI _ _ _ _ Run Mm)|apply YaT|exact Fit|exact Tail].
Qed.
Definition Yef7(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark Yeev(Ydn false)).
Local Abbreviation sites_aa:=(YedO prefix_leaf Yeev body_aa).
Example ordinary_copy_sites:filter Yef7 sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then[Ybx0;snd Ybx1;panLang.Const(n2w 32)]else[Ybwz;fst Ybx1;panLang.Const(n2w 20)].
Lemma Yef8 {F}(s:state 64 F)keys k high vs dv nv:Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->Ybx3 keys k ->extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) -> (forall d rest x ak,copy_args high=d::rest ->YeeY d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\ w2n dv+w2n nv<=dimword 64/\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold Ybx3 in Room;change heapEnd with 33806089704 in Room.
set(base:=YgU keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,YgU;rewrite word_mul_n2w;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s Ybwz=Some(ValWord base))by(exact(YuZ s _ _ _ _ _ Keys K)).
assert(E:eval s Ybx0=Some(ValWord(base+n2w 20)%w)).
{ unfold Ybx0;cbn[eval extra.OPT_MMAP];unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;lazymatch goal with|-context[eval s ?e]=>destruct(eval s e)eqn:Src end;cbn[eval];intros V A N;try discriminate V;injection V as<-;cbn[nth_error]in A,N;injection A as<-;injection N as<-.
all:split;[intros d rest x ak[= <- <-] [= <-]Ak;unfold Ya in Keys;rewrite Keys in Ak;injection Ak as<-;lia|change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->List.In q sites_aa ->YN q(strlit "memcpy")args ->memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Yef7 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yef7 sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high& ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys&k&Keys&K&Room).
exact(Yef8 u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qb1K.
Module QLq.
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
Import QbY Qmz QaX QbH QHT QoW QVe QUQ QEc QY QaR QbP Qab QaJ.
Theorem Yef9 {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLs u ->exists iter ls rv last,reached QG.entry_call start YdI iter/\reached YdI iter YLs u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Ym9 ls One/\ evaluate(Ym9,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ Yj u=Yj last/\clock u=clock last.
Proof.
intros M Site;destruct(YeW _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yl0[seq_second;seq_first]Ycp0 _ _ _ _ _ YLs iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym9,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.
Lemma active_transaction_iteration {F}(s:state 64 F):Yan tx_guard s=true ->reached Yet s YdI(dec_clock s).
Proof.
intros Active;unfold Yan in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,Yj v=Yj u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached QG.entry_call start Ym9 u ->evaluate(Ym9,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma YefA init head j:mapped start ->reached QG.entry_call start(Seq Yet YfC)init ->earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(YcpG _ _ _ Hist)as Loop.
assert(At:reached QG.entry_call start Yet prior)by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(YeAD I Frame start lower Decode Body(dec_clock prior)s M Iter H0 Cut).
apply(Frame prior(dec_clock prior)eq_refl);apply(IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem YefB en:mapped start ->reached QG.entry_call start Yaf en ->lower<=clock en -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(Ycp7 start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Called))as Tcall.
destruct(Yef9 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkT _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(YefA init head j M R Hist T(Seed init R))as Ih.
assert(Rd:reached QG.entry_call start Ym9(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head(set_locals ls(dec_clock(dec_clock head)))eq_refl Ih))as Iz.
exact(Frame last en(eq_trans Fen Fu)Iz).
Qed.
End Prefix.
End QLq.
Module QJz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC Qwq Qwt Qeu QdB Qe3 Qqu QhG Qhp QcY Qan Qah Qai QQ QG QN QJ Qaf QY Qae QbO Qbh QbC QcA Qdi QbG Qa0 QaT QcP Qbl QdQ Qau Qat Qay Qas Qcq Qab QU Qac QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Lemma YefC {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra(regions:word 64->N->Prop)hp next:YcK bs pl rows n bo arr tx log buf extra en ->Ya3 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) -> (forall b len,regions b len ->extra b len \/ (88<=w2n b/\24<=len/\w2n hp<=w2n b/\w2n b+len<=w2n next)) ->YcK bs pl rows n bo arr tx log buf regions last.
Proof.
intros(G&Bounds&ExtraApart)Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in*.
destruct G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaV last bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaV last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yd6 last next owns(old++fresh)).
{ apply(Yyc en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydo en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+intros top H b len E;unfold Yn in H;rewrite Stop in H;injection H as<-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+intros top os fs H B T Gr' item I.
destruct(YqU last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_&_&Above&_)].
*exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
*pose proof(Ydo en hp item d size(proj1(proj1 Gr item I))Seg).
unfold YU;lia.
Qed.
Lemma Y2a {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:YcK bs pl rows n bo arr tx log buf extra en ->Ya3 last bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn en hp ->Yn last next ->w2n hp<=w2n next ->memaddrs last=memaddrs en ->be last=be en -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->YcK bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(YefC en last bs pl rows n bo arr tx log buf extra extra hp next L G H T Grow Dom Byte Old(fun _ _ R=>or_introl R)).
Qed.
Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcK bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YC b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart) (hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkG en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeCz input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Dir Snap ltac:(intros b len R;pose proof(Yvw en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeD2 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd6C input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Y2a en last bs pl rows n bo arr tx log buf extra hp next(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros b len a E[L H];destruct(EF b len E)as(A&B).
specialize(Bounds hp(proj1 Dir)b len E);apply Keep;lia.
Qed.
Import Qag QT Qks Qjb.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma YefD:keeps_key YaG Ytq optional=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YcK bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcK bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YC b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YefD Here));exact Nib.
Qed.
End QJz.
Module Qb1L.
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
Import QG QJ Qav Qbp QQ QtW Qan QlY Qcr QlJ QE3 Qx8 QI0 QaX QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example early_sender_exclusion:forallb(YaF YeSL YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YefE {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YeSL YKO a=true ->YeSL p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YefF {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YeSL p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YefE YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YefE Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YefE YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qag.
Theorem YefG {F}(start alloc u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YEf alloc ->reached YEf alloc p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M B At Path;destruct(YefF start alloc YEf M B eq_refl At)as(S&P&Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb6;rewrite(proj2(Yai _ _ Cs _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_st")YU7 YEf=true)Path)), (proj2(Yai _ _ Cp _ _ _ _ C(eq_refl:keeps_key(strlit "keccak_pad")YU7 YEf=true)Path));auto.
Qed.
Theorem YefH {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M B Site;destruct(YeW _ _ _ _ start u recovery_sender_route(proj1 M)Site)as(s&At&p&z& [= <-] &Edge&_& <-).
exact(YefG start s z sender_body M B At(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
Qed.
End Qb1L.
Module Qb1M.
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
Import Qag Qcr Qad QT QaM QaD QaY QaA QU QlY QfL Qr5 QaP Qbb.
Local Opaque evaluate Yi.
Import QFo Qaej QwU.
Definition YefI:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition YefJ:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq YbJN(panLang.Return(panLang.Const(n2w 0))).
Definition YefK:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma YefL {F} (s t:state 64 F)st pad frontier:code s=Yi ->Yb6 s st pad frontier ->evaluate(YefI,s)=(None,t) ->Yb6 t st pad frontier.
Proof.
intros C(S&P&Bound)E;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
unfold Yb6;rewrite(Yap _ _ Cs(YefI,s)C eq_refl _ _ E), (Yap _ _ Cp(YefI,s)C eq_refl _ _ E);auto.
Qed.
Import QaWV Qdm.
Theorem YefM {F} (s t:state 64 F)tx cid hp sender st pad frontier ret frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp -> (forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender -> (forall(entry last:state 64 F)value,reached YbJD s YbJE entry ->code entry=Yi ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 72))) ->Yb6 entry st pad frontier ->evaluate(YbJE,entry)=(Some(panSem.Return value),last) ->holds frame(memory entry) ->holds frame(memory last)) ->evaluate(YbJD,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(Ycmn s t(strlit "pk")72 YbJG hp ret C Hp Hi ltac:(discriminate)eq_refl E)as(u&last&AtTag&Tail&Cu&Mark&Pk&Mu&Gu&Space&Cap&Names&Gt&Mt&_).
destruct(YdA YefK YbJF u last ret(fun a b v R=>Y3h YefK eq_refl a b _ R)Tail)as(v&Tag&Calls).
destruct(YF5(local_arg "pk")_ u v hp(w2n hp)1 Pk ltac:(lia)Tag)as(Lv&Gv&W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame(memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag)Cu).
assert(Lay:Yb6 v st pad frontier).
{ destruct Layout as(St&Pad&Rest);unfold Yb6;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=Yab hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next))by(rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(YaE YefI(Seq YefJ release_return)v last ret eq_refl Calls)as(z&Pub&Suffix).
pose proof(YefL v z _ _ _ Cv Lay Pub)as Lz.
pose proof(Yig _ _ _ _ Pub)as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub)Cv)as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(YbM _ _ _ _ _ Pub Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Rcall:reached YbJD s YefI v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached YbJD s pc(set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(YkA _ _ _ _ Pub)]]]. }
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:Ya v(strlit "chain_id")cid)by(unfold Ya;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:Ya v(strlit "pk")hp)by(unfold Ya;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs)in A.
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Tv,Iv,(Ybg _ _ _ _ Pv)in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(YbJE,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
split;[exact(YdNO entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as(Hz&Oz).
destruct(YaE YefJ release_return z last ret eq_refl Suffix)as(y&Address&Final).
pose proof(Yig _ _ _ _ Address)as La.
assert(Oy:holds frame(memory y)).
{ destruct(YbM _ _ _ _ _ Address Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
assert(Pz:Ya z(strlit "pk")hp)by(unfold Ya;rewrite Lpub,Lv;exact Pk).
assert(Outz:Ya z(strlit "out20")sender)by(unfold Ya;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn[extra.OPT_MMAP local_arg eval]in A;rewrite Pz,Outz in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(Yh guestFn_sender_address_from_public_key,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
refine(YbJQ entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia)Run frame Above _ _ Oz).
- unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K[_ Over];specialize(Below k K);lia. }
destruct(YaE YbJN _ y last ret eq_refl Final)as(end_&Release&Ret).
assert(My:Ya y(strlit "mark")hp)by(unfold Ya;rewrite La,Lpub,Lv;exact Mark).
destruct(YdNM y end_ hp(eq_trans(evaluate_code_invariant _ _ _ _ Address)Cz)My Release)as(Ptr&Mem).
destruct(Yml end_ last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qb1M.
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
Import QT QJ QFo Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QIM QIu Qnn Qsq Qar QQ Qac QCX Qgc Qcr QaY QeZ QaP QU.
Definition YefN {F}(en:state 64 F) (a:word64) :=forall u,reached YbJE en YbEU u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp/\w2n a+8<=w2n hp.
Definition YefO {F}(en:state 64 F) (a:word64) :=forall u,reached YbJE en hash_body u ->exists st pad frontier out n,Yb6 u st pad frontier/\w2n frontier<=w2n a/\ Ya u(strlit "out")out/\Ya u(strlit "n")n/\w2n a+8<=w2n out/\w2n out+32<=dimword 64.
Definition YefP {F}(en:state 64 F) (a:word64) :=forall u t rv,reached YbJE en Y5s u ->evaluate(Y5s,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Theorem YefQ {F}(en z:state 64 F)a rv:mapped en ->YefN en a ->YefO en a ->YefP en a ->evaluate(YbJE,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(YeRn en z a rv(proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeRl in Ok;apply existsb_exists in Ok as(nm&In&Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look(Yh guestFn_tx_encode_generic);destruct(Enc _ At)as(hp&fp&sp&Ar&Ord&Low).
destruct(Ychb u t hp fp sp v Mu Ar Ord Body)as(next&_&_&_&Frame);exact(Frame a Low).
- lookup_merge_table_body Look(Yh guestFn_keccak256);destruct(Hash _ At)as(st&pad&frontier&out&n& (St&Pad&Ast&Apad&Bs&Bp) &Low&Out&Len&Disj&Fit).
rewrite<-(n2w_w2n n)in Len.
apply(YbnG u t st pad out(w2n n)v(proj1 Mu)St Pad Out Len(w2n_lt n)Ast Apad ltac:(pose proof(w2n_lt a);lia)ltac:(pose proof(w2n_lt a);lia)Fit Body(Yja a(memory u a))).
+unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
+reflexivity.
- lookup_merge_table_body Look(Yh guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qb1N.
Module Qb1O.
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
Import QT QJ QFo Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QQ Qac Qcr QaP QU Qb1M Qb1N Qad.
Theorem YefR {F}(s t:state 64 F)tx cid hp sender st pad frontier(a:word64)rv:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yb6 s st pad frontier ->Ya s(strlit "tx")tx ->Ya s(strlit "chain_id")cid ->Ya s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender -> (forall entry,reached YbJD s YbJE entry ->Ya entry(strlit "tx")tx ->Ya entry(strlit "chain_id")cid ->Ya entry(strlit "out64")(hp+n2w 1)%w ->YefN entry a/\YefO entry a/\YefP entry a) ->evaluate(YbJD,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(YefM s t tx cid hp sender st pad frontier rv(Yja a(memory s a)) (proj1 M)Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc&Hash&Curve).
change(memory last a=memory s a);rewrite(YefQ entry last a v(path_mapped _ _ _ _ M At)Enc Hash Curve Body);exact Own.
Qed.
End Qb1O.
Module QWf.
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
Import QJ Qx8 QaX QU QN QT QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFo QbL.
Definition YefS:exp 64:=match sender_body with Seq(panLang.Call _ _[_;e;_])_=>e|_=>Const(n2w 0)end.
Definition YCG:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id") [Var Local(strlit "tx");YefS;Var Local(strlit "sender")].
Definition YefT:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq YCG YefT.
Proof. reflexivity. Qed.
Lemma YefU(v c:panSem.v 64) (sender:word64)pc ls sh:lookup_code Yi(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->pc=YbJD/\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\ FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP Yi(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(YbJD,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(YfD v(eq_sym V))as[tx ->];destruct(YfD c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qdm.
Theorem YefV {F}(s t:state 64 F)sender:code s=Yi ->Ya s(strlit "sender")sender ->evaluate(YCG,s)=(None,t) ->exists en last rv tx cid,reached YCG s YbJD en/\ evaluate(YbJD,en)=(Some(panSem.Return rv),last) /\ Ya en(strlit "tx")tx/\Ya en(strlit "chain_id")cid/\Ya en(strlit "out20")sender/\ globals en=globals s/\memory en=memory s/\memory t=memory last/\globals t=globals last.
Proof.
intros C Send E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(R:reached YCG s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");YefS;Var Local(strlit "sender")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s YefS)as[c|];[|discriminate];injection Args as<-.
rewrite C in Look;destruct(YefU v c sender _ _ _ Look)as(-> &tx&cid&Tx&Id&Out).
exists(set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End QWf.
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
Import QT QN QJ Qav Qac QQ Qar Qci Qai Qc7 QY QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qnn.
Definition YefW(p:prog 64):=match p with DecCall k _ f _(DecCall l _ g _ _)=>bool_decide(k=strlit "bound") &&bool_decide(f=strlit "tx_encode_bound") &&bool_decide(l=strlit "buf") &&bool_decide(g=strlit "alloc")|_=>false end.
Import Qdo Qe9 Qdr Qea QWf QFo Qb1N Qgv ProtectedGlobal Qx8.
Example generic_encoder_outside_writers:forallb(YaF YefW Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:YD7 YCG=true.
Proof. vm_compute;reflexivity. Qed.
Import Qae Qad.
Theorem YefX {F}(start s t pk:state 64 F)lower hp a:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCG,s)=(None,t) ->lower<=clock t ->Yn s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yy ->reached YCG s YbJE pk ->YefN pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached QG.entry_call start YCG s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(Yxf _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:YZ u).
{ eapply(Yli YefW start u YbEU lower);try eassumption;try reflexivity;try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:Ykg(Ylf(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(YpQ YefW YCG s u YbEU(w2n a+8)generic_encoder_outside_writers(proj1(path_mapped _ _ _ _ Map Recovery))sender_call_floor_check Floor Here eq_refl)as(next&Ptr&Bound).
destruct Arenas as(cap&fp&sp&Pointers&Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as<-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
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
Import QJ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL QaY Qaf Qc9 QcC QWf.
Definition YefY(p:prog 64):=match p with|Dec k One(Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i") |_=>false end.
Definition YefZ(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:YAU YefY Ymt YefZ/\YefY hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yefa(vs:list(panSem.v 64))pc ls sh:lookup_code Yi(strlit "keccak256")vs=Some(pc,(ls,sh)) ->exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[=_<- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(YfD n(eq_sym N))as[len ->];destruct(YfD out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem Yefb {F}(s u:state 64 F):code s=Yi ->reached YCG s hash_body u ->exists dst n,Ya u(strlit "out")dst/\Ya u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D&P) &Hit).
destruct(Ygi YefY Ymt YefZ D P YCG s u hash_body C eq_refl eq_refl At Hit)as(p&v&Seen&_& [No|(f&args&ls&rt&Fn&_& (vs&A&Look&_) & ->)]);[discriminate|].
unfold YefZ in Fn;apply bool_decide_spec in Fn;subst f;rewrite(YJ _ _ C _ _ Seen)in Look.
destruct(Yefa _ _ _ _ Look)as(n&out&N&O);exists out,n;exact(conj O N).
Qed.
End Qb1Q.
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
Import QG QJ Qav Qbp Qaf QN QT Qad Qax QU Qeb QfL Qak Qbw QFo.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yefc {F} mark allow k sh f args b target(s dest:state 64 F):forallb(YaF mark allow)(functions guestAst)=true ->code s=Yi ->mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->reached(DecCall k sh f args b)s target dest ->exists pc ls rt v z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let bound:=set_var k v(set_locals(locals s)z)in child_run(DecCall k sh f args b)s b bound/\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaU mark allow Closed _ _ _ _(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition Yefd(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem Yefe {F} mark target key size tail(s dest:state 64 F)hp:forallb(YaF mark Yefd)(functions guestAst)=true ->mark(YbJC key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->mark target=true ->size<dimword 64 ->code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached(YbJC key size tail)s target dest ->exists u,reached(YbJC key size tail)s tail u/\reached tail u target dest/\ Ya u key hp/\w2n hp+size<=w2n(Yab hp(n2w size))<=w2n Yy.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(Yefc _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)as(pc&ls&rt&val&z& (args&A&L&_) &Run&Edge&Tail).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOx L)as ->.
destruct(Yml(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
destruct(Yefc _ _ _ _ _ _ _ _ _ _ Closed(C:code bound=Yi)Off2 eq_refl Hit Tail)as(pc2&ls2&rt2&v&mid& (vs&Args&Look&_) &Body&Edge2&After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdX(set_locals ls2(dec_clock bound))mid(n2w size)v C Arg Body)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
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
Import QG QJ Qav Qbp QaX QU QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFo QbL QaY Qaf Qbp Qav Qb1Q Qb1R.
Definition Yeff(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) ["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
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
Example nonhash_recovery_closed:forallb(YaF YefY Yeff)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yefg:=Yh guestFn_signature_recovery_parameters.
Definition Yefh:=match YbJH with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Yefi(v c:panSem.v 64)(hp:word64)pc ls rt:lookup_code Yi(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->pc=Yefg/\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP Yi(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(Yefg,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem Yefj {F}(en u:state 64 F)hp:code en=Yi ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->reached YbJE en hash_body u ->exists entry,reached YbJE en Yefg entry/\reached Yefg entry hash_body u/\ Ya entry(strlit "out_hash")hp/\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy.
Proof.
intros C Hp Top At.
destruct(Yefe YefY hash_body(strlit "h")32 YbJH en u hp ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s&Seen&Path&H&Fit).
pose proof(YJ _ _ C _ _ Seen)as Cs.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters") [Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]Yefh)s q t)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as<-.
rewrite Cs in Look;destruct(Yefi v c hp _ _ _ Look)as(-> &Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(YaU YefY Yeff nonhash_recovery_closed _ _ _ _(YJ _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)) (eq_refl:excludes_site YefY Yeff Yefh=true)Tail)as No;discriminate No.
Qed.
End Qb1S.
Module Qb1T.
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
Import QG QJ Qav Qbp QaX QbH QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL Qbp Qav QaO QY QbH.
Section Trace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=if stop p then true else if target p then false else if excludes_site target allow p then true else match p with|Seq a b=>trace_local a&&framed key a&&trace_local b|If _ a b=>trace_local a&&trace_local b|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k))&&trace_local b|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(YaF target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition Yefk p s:=exists q u,stop q=true/\reached p s q u/\reached q u dst last/\FLOOKUP(locals u)key=Some value.
Lemma Yefl p s q u:child_run p s q u ->Yefk q u ->Yefk p s.
Proof. intros Edge(b&t&S&At&To&K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma Yefm p s:code s=Yi ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->Yefk p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn[trace_local]in Check;lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex; [pose proof(YaU _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(q&u&Edge&Tail)];[rewrite Eq in T;congruence|];apply(Yefl _ _ _ _ Edge);pose proof(YfB _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4Q _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+apply IHp1;assumption.
+apply IHp2;try assumption;erewrite Ybf;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with|- Yefk(if ?cond then _ else _)_=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Closed _ _ _ _ _ _ C E Safe)as X;pose proof(YaU _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+apply IHp;try assumption;change(FLOOKUP(locals s0|+ (m,val))key=Some value);rewrite(Y4Q _ _ _ _ Diff);exact K.
Qed.
End Trace.
Section WordTrace.
Variables(target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition Yefn:=Yefk stop key dst last(ValWord w).
Hypothesis Closed:forallb(YaF target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma Yefo p s:code s=Yi ->trace_local target stop allow key p=true ->Ya s key w ->reached p s dst last ->Yefn p s.
Proof. exact(Yefm target stop allow key dst last(ValWord w)Closed Hit p s). Qed.
End WordTrace.
End Qb1T.
Module Qb1U.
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
Import QG QJ Qbp QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL QaY Qbp.
Import list.
Lemma Yefp {F}(s:state 64 F)args k(w:word64)vs:Ya s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma Yefq(ps:list(varname*shape))(us:list(panSem.v 64))k sh v fm:List.length ps=List.length us ->FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t]ps IH];intros[|u us]fm E;try discriminate E.
- change(FLOOKUP(fm|+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us(fm|+ (n,u)));cbn in E;lia.
Qed.
Definition Yefr(discard:bool)f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma Yefs {F}(s dest:state 64 F)discard f args key(w:word64)target ps k body rt:code s=Yi ->Ya s key w ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->Yefr discard f(args++[Var Local key])<>target ->reached(Yefr discard f(args++[Var Local key]))s target dest ->exists en,reached body en target dest/\Ya en k w/\code en=Yi.
Proof.
intros C K Len Fn Ne Path;destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[contradiction|].
assert(Ent:exists ls rt',QJ.entry_call s f(args++[Var Local key])q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls&sh& (vs&Args&Look&_) & ->).
destruct(Yefp s args key w vs K Args)as(us& -> &N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply Yefq;lia|exact C]].
Qed.
End Qb1U.
Module Qb1V.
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
Import QJ Qav Qbp QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL QaY Qaf Qbp Qav Qb1Q Qb1S Qb1T Qb1U.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition Yeft:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition Yefu k:=strlit(match k with|Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition Yefv k:=Yh(match k with|Signpre155=>guestFn_signing_hash_pre155|Sign155=>guestFn_signing_hash_155|Sign2930=>guestFn_signing_hash_2930|Sign1559=>guestFn_signing_hash_1559|Sign4844=>guestFn_signing_hash_4844|Sign7702=>guestFn_signing_hash_7702 end).
Definition Yefw k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition Yefx k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition Yefy k:=Yefr true(Yefu k)(Yefw k++[local_arg "out_hash"]).
Definition Yefz(p:prog 64)k:=match p with|panLang.Call(Some(None,None))f[Var Local x;Var Local o]=>match k with Sign155=>false|_=>bool_decide((f,x,o)=(Yefu k,strlit "tx",strlit "out_hash"))end|panLang.Call(Some(None,None))f[Var Local x;Var Local c;Var Local o]=>match k with Sign155=>bool_decide((f,x,c,o)=(Yefu k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end|_=>false end.
Definition Yeg0(p:prog 64):=existsb(Yefz p)Yeft.
Definition Yeg1:=Yh guestFn_tx_signing_hash_mode.
Definition Yeg2 k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition Yeg3:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition YdP2:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition Yeg4:=Yefr true(strlit "keccak256")(YdP2++[local_arg "out"]).
Definition Yeg5(p:prog 64):=match p with|panLang.Call(Some(None,None))f[RField i(Var Local x);RField j(Var Local y);Var Local o]=>bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out")) |_=>false end.
Example signing_argument_routes:trace_local YefY Yeg0 Yeff(strlit "out_hash")Yefg=true/\ trace_local YefY Yeg5 Yeff(strlit "out")Yeg1=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yeg6 p:Yeg0 p=true ->exists k,p=Yefy k.
Proof.
unfold Yeg0;intros Found;apply existsb_exists in Found as(k&_&Found);exists k.
destruct k;unfold Yefz in Found;repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma Yeg7 p:Yeg5 p=true ->p=Yeg4.
Proof.
unfold Yeg5;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition Yeg8(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma Yeg9 {F}(en u:state 64 F):code en=Yi ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_& <-)|(q&t&Edge&Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(YaU YefY Yeg8 ltac:(vm_compute;reflexivity)rest _ hash_body u(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as No;discriminate No.
Qed.
Theorem YegA {F}(en u:state 64 F)hp:code en=Yi ->Ya en(strlit "out_hash")hp ->reached Yefg en hash_body u ->Ya u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants&Hash).
destruct(Yefo _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:YefY hash_body=true)_ _ C Variants Out At)as(p&caller&Choice&Site&To&Bound);destruct(Yeg6 p Choice)as(k& ->).
pose proof(YJ _ _ C _ _ Site)as C1.
destruct(Yefs caller u true(Yefu k)(Yefw k)(strlit "out_hash")hp hash_body(Yefx k)(strlit "out")(Yefv k)One C1 Bound ltac:(destruct k;reflexivity)ltac:(destruct k;vm_compute;reflexivity)ltac:(discriminate)To)as(wrapper&W&H&Cw).
assert(Route:Yefv k=Yefr false(strlit "tx_signing_hash_mode")(Yeg2 k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(Yefs wrapper u false(strlit "tx_signing_hash_mode")(Yeg2 k)(strlit "out")hp hash_body Yeg3(strlit "out")Yeg1 One Cw H eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)W)as(mode&R&O&Cm).
destruct(Yefo _ _ _ _ _ _ _ nonhash_recovery_closed(eq_refl:YefY hash_body=true)_ _ Cm Hash O R)as(q&call&Mark&Where&Go&V).
apply Yeg7 in Mark;subst q.
destruct(Yefs call u true(strlit "keccak256")YdP2(strlit "out")hp hash_body[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(YJ _ _ Cm _ _ Where)V eq_refl ltac:(vm_compute;reflexivity)ltac:(discriminate)Go)as(entry&E&Dst&Ce).
rewrite(Yeg9 entry u Ce E);exact Dst.
Qed.
End Qb1V.
Module Qb1W.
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
Import QG QJ Qav QQ Qan Qcr Qx8 QI0 QaX QU QN QT Qad Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbL Qb1L Qb1N QWf QY QFo.
Import Qb1P ProtectedGlobal.
Import Qb1V Qb1S Qb1Q Qaf Qdo Qdr Qea Qc7 Qav.
Definition YegB(p:prog 64):=match p with DecCall _ _ f[] (DecCall k _ g _ _)=>bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(YaF YegB Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaY Qae Qad.
Theorem YegC {F}(start s pk:state 64 F)hp a:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->reached YCG s YbJE pk ->YefO pk a.
Proof.
intros Map Base Seen Heap(Below&Limit)Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(Yefb s u Code Here)as(dst&n&Dst&Len).
assert(Floor:Ykg(Ylf(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(YpQ YegB YCG s pk YbJE(w2n a+8)public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf&Buf&Gap&Fit).
pose proof(YJ _ _ Code _ _ Public)as Cp.
destruct(Yefj pk u buf Cp Buf Fit At)as(entry&From&To&Out&Size).
pose proof(YegA entry u buf(YJ _ _ Cp _ _ From)Out To)as Same.
unfold Ya in Dst,Same;rewrite Dst in Same;injection Same as<-.
assert(Layout:Yb6 u Yc1 Yc0 YG).
{ destruct(YeW _ _ _ _ start s recovery_sender_route(proj1 Map)Seen)as(alloc&Visit&p&ready& [= <-] &Edge&_& <-).
eapply(YefG start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists Yc1,Yc0,YG,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(Yab dst(n2w 32)));lia.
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
Import QG QJ Qav Qaf QN QT Qad Qax QU Qbw QbH.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahV QaX Qaym Qdo Qea Qdr Qe9 Qc7 QG.
Theorem YegD {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F)low:let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->branch_slot_route key ds tail=true ->alloc_mark site=true ->forallb(YaF alloc_mark Qc7.writer_family)(functions guestAst)=true ->YD7 root=true ->size<dimword 64 ->code start=Yi ->reached QG.entry_call start root initial ->Ykg(Ylf low)initial ->reached root initial goal last ->exists b,Ya last key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(YdXe _ _ _ _ _ _ _ _ U Safe C Begin At)as(s&Seen&q&u&D&E&Tail).
change(Some tail=Some q)in D;injection D as<-.
pose proof(YJ _ _ C _ _ Begin)as Ci;pose proof(YJ _ _ Ci _ _ Seen)as Cs.
destruct(YpQ alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b&Hp&Low&High).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc&ls&rt&val&t& (vs&Args&Look&_) &Run&En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as<-.
rewrite Cs in Look;destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(w&V&Arg& ->);injection V as<-.
destruct(YdX(set_locals ls(dec_clock s))t(n2w size)val Cs Arg Run)as(h&Name&Room&Cap& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as<-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold Ya;rewrite(YeSU _ _ _ _ _ _ _(proj2 U)Slot(YfB _ _ _ _ Cs E)Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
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
Import QG QJ Qav QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahV QaX Qaym Qea Qdr Qc7 QG Qb1X QWf QIu Qde QIJ QaKg.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition YegE(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition YegF(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition YegG(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition YegH(k:point_use):=match k with normalize_sum=>Yh guestFn_ec_mul2|_=>Y5s end.
Definition YegI k:=match find_binding(YegE k)(YegH k)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YegJ k(p:prog 64):=match p with|panLang.Call _ f(Var Local x::_)|DecCall _ _ f(Var Local x::_)_=>bool_decide(f=YegG k/\x=YegE k)|_=>false end.
Definition YegK k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=YegE k)|_=>false end.
Definition YegL k:=List.hd[](lexical_paths(YegJ k)(YegI k)).
Definition YegM k:=lexical_at(YegL k)(YegI k).
Example point_use_routes k:unique_route(binding_tail::YegL k)(YegJ k)(DecCall(YegE k)One(strlit "alloc")[Const(n2w 96)](YegI k))(YegM k) /\ route_root_checks(binding_tail::YegL k)(YegJ k)YCG=true/\ branch_slot_route(YegE k)(YegL k)(YegI k)=true/\ forallb(YaF(YegK k)Qc7.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YegN {F} k(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s(YegM k)u ->exists b,Ya u(YegE k)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(YegD YCG(YegL k)(YegJ k)(YegK k)(YegE k)96(YegI k)(YegM k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qea Qdr Qc7 QG QWf QcC Qaq QaW QDF QIJ Qb1Y.
Import list.
Lemma YegO(names:list varname)(args:list(panSem.v 64))tab k:forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab|++ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros[|v vs]tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab|+ (x,v)) |++ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma YegP {F}(s:state 64 F)f arg rest k(b:word64)ps sh body rt pc ls r:code s=Yi ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->FLOOKUP Yi f=Some((k,sh)::ps,(body,rt)) ->QJ.entry_call s f(arg::rest)pc ls r ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D(vs&A&L&_);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as<-|discriminate].
rewrite C in L;destruct(YcrV _ _ _ _ D _ _ _ _ L)as(_& ->);unfold Ya.
change(FLOOKUP((FEMPTY|+ (k,ValWord b)) |++ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite YegO by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition YegQ wide:=if wide:bool then Yh guestFn_ec_mul2 else Yh guestFn_ec_to_affine.
Definition YegR wide:=strlit(if wide:bool then "out" else "pt").
Definition YegS wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition YegT wide(p:prog 64):=if wide:bool then match p with|Seq(panLang.Call _ f[Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end else match p with Dec k _(panLang.Load _(Op asm.Add[Var Local n;Const w]))(DecCall d _ g _(Seq _(DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64/\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition YegU wide(p:prog 64):=YegT wide p.
Definition YegV wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=YegS wide)|_=>false end.
Example point_body_origins wide:forallb(Yrn(YegU wide)(fun f=>bool_decide(f=YegS wide)))(functions guestAst)=true/\ forallb(YaF(Yip(YegU wide)(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YeM(YegV wide)YCG=(if wide then[YegM multiply_out]else[YegM normalize_sum;YegM normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]); (strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma YegW {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(YegE k)b ->YN(YegM k)(YegG k)args ->QJ.entry_call s(YegG k)args(YegQ(match k with multiply_out=>true|_=>false end))ls rt ->Ya(set_locals ls(dec_clock s))(YegF k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_<-].
- eapply(YegP s(strlit "ec_mul2")(Var Local(strlit "pq"))_ _ _ multiparameters One(Yh guestFn_ec_mul2)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(YegP s(strlit "ec_to_affine")(Var Local(strlit "pq"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(YegP s(strlit "ec_to_affine")(Var Local(strlit "sum"))_ _ _[]One(Yh guestFn_ec_to_affine)One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem YegX {F}wide(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s(YegQ wide)u ->exists b,Ya u(YegR wide)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Ygi(YegU wide)(fun _=>false)(fun f=>bool_decide(f=YegS wide))D Parents YCG s u(YegQ wide)Cs ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:YegV wide p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[YegV];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(YegM ?k)_=>destruct(YegN k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(YegW k st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qea Qdr Qc7 QG Qb1X QWf QIu QcC Qaq QaW QDF Qde.
Definition YegY:=match find_binding(strlit "okr")Y5s with Some b=>b|None=>Skip end.
Definition YegZ(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition Yega(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition Yegb(p:prog 64):=match p with Dec k _(Var Local x)_=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition Yegc(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:unique_route[binding_tail]YegZ(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]YegY)YegY/\ forallb(YaF Yega Qc7.writer_family)(functions guestAst)=true/\ forallb(Yrn Yegb Yegc)(functions guestAst)=true/\ forallb(YaF(Yip Yegb(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YeM YegZ YCG=[YegY].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yegd(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>Yegc f|_=>false end.
Example all_decompress_callers:YeM Yegd YCG=[YegY].
Proof. vm_compute;reflexivity. Qed.
Lemma Yege {F}(s:state 64 F)args ls rt b:code s=Yi ->Ya s(strlit "pr")b ->YN YegY(strlit "secp256k1_decompress_r")args ->QJ.entry_call s(strlit "secp256k1_decompress_r")args(Yh guestFn_secp256k1_decompress_r)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call(vs&Args&Look&_).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_<-];cbn[OPT_MMAP eval]in Args;unfold Ya in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yh guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(YcrV _ _ _ _ D _ _ _ _ Look)as(_& ->);reflexivity.
Qed.
Theorem Yegf {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Ygi Yegb(fun _=>false)Yegc Decl Parents YCG s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Yegd p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(YegD YCG[]YegZ Yega(strlit "pr")96 YegY YegY start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(Yege st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto].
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
Import QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qeg Qb1Z Qo7 Qc7 Qav.
Example multiplication_entry_observed:forallb(YaF(YegU true)Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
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
Import QG QJ Qav Qaf QN QT Qad QU QFo.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahV QaX Qaym Qea Qdr Qc7 QG Qb1X QWf QIu Qde QIJ QaKg Qo7.
Inductive emission_link:=Y2L|public_curve|emit_x|emit_y.
Definition Yegg k:=match k with Y2L=>YbJD|public_curve=>YbJE|_=>Y5s end.
Definition Yegh k:=match k with Y2L=>match find_binding(strlit "pk")YbJD with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>Yegg k end.
Definition source_slot k:=strlit(match k with Y2L=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition Yegi k:=strlit(match k with Y2L=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition Yegj k(p:prog 64):=match k,p with|Y2L,panLang.Call _ f[Var Local tx;Var Local cid;_]=>bool_decide(f=Yegi k/\tx=strlit "tx" /\cid=strlit "chain_id") |public_curve,DecCall _ _ f[_;_;_;_;Var Local o]_=>bool_decide(f=Yegi k/\o=strlit "out64") |emit_x,panLang.Call _ f[Var Local x;_]|emit_y,panLang.Call _ f[Var Local x;_]=>bool_decide(f=Yegi k/\x=strlit(match k with emit_y=>"qy"|_=>"qx" end)) |_,_=>false end.
Definition Yegk k:=List.hd[](lexical_paths(Yegj k)(Yegh k)).
Definition Yegl k:=lexical_at(Yegk k)(Yegh k).
Definition Yegm(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:unique_route(binding_tail::Yegk Y2L)(Yegj Y2L) (DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](Yegh Y2L))(Yegl Y2L) /\ route_root_checks(binding_tail::Yegk Y2L)(Yegj Y2L)YCG=true/\ branch_slot_route(strlit "pk")(Yegk Y2L)(Yegh Y2L)=true/\ forallb(YaF Yegm Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:unique_route(Yegk k)(Yegj k)(Yegh k)(Yegl k) /\ route_root_checks(Yegk k)(Yegj k)YCG=true/\branch_slot_route(source_slot k)(Yegk k)(Yegh k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Yegn {F}(start s t:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s(Yegl Y2L)t ->exists b,Ya t(strlit "pk")b/\low<=w2n b/\w2n b+72<=w2n Yy.
Proof.
intros C R H P;destruct key_buffer_routes as(U&S&K&Cl).
exact(YegD YCG _ _ _(strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity)eq_refl C R H P).
Qed.
Theorem Yego {F} k(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YCG s ->reached YCG s(Yegl k)t ->exists en,reached YCG s(Yegh k)en/\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U&Safe&Slot).
destruct(YdXe _ _ _ _ _ _ _ _ U Safe C R P)as(en&From&Way);exists en;split;[exact From|].
exact(YeSU _ _ _ _ _ _ _ U Slot(YJ _ _(YJ _ _ C _ _ R)_ _ From)Way).
Qed.
End Qb1c.
Module Qb1d.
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
Import QJ QG QT QN QU QDF Qb1U.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Lemma Yegp {F}(s:state 64 F)args e(w:word64)vs:eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn[app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as<-;exists[];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as<-;destruct(IH z eq_refl)as(us& -> &N);exists(v::us);cbn;auto.
Qed.
Lemma Yegq {F}(s:state 64 F)f args e(b:word64)ps k body rt pc ls sh:code s=Yi ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->FLOOKUP Yi f=Some(ps++[(k,One)],(body,rt)) ->QJ.entry_call s f(args++[e])pc ls sh ->Ya(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D(vs&A&Look&_);destruct(Yegp s args e b vs V A)as(us& -> &N).
rewrite C in Look;destruct(YcrV _ _ _ _ D _ _ _ _ Look)as(_& ->);apply Yefq;lia.
Qed.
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
Import QG QJ QN QT QU QFo.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qc7 QG QIu Qaq QIJ Qb1c Qb1d Qo7.
Definition Yegr k:=match Yegl k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[]end.
Definition Yegs k:=List.removelast(Yegr k).
Definition Yegt k:=match k with Y2L=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with Y2L|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(Yegt k))]|_=>Var Local(source_slot k)end.
Definition Yegu k(b:word64):=match k with Y2L|emit_y=>(b+n2w(Yegt k))%w|_=>b end.
Definition Yegv k:=match k with Y2L=>YbJE|public_curve=>Y5s|_=>YdNT end.
Definition Yegw k:=strlit(match k with Y2L=>"out64"|_=>"out" end).
Definition Yegx k:=let word4:=Comb[One;One;One;One]in match k with Y2L=>[(strlit "tx",One);(strlit "chain_id",One)] |public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)] |_=>[(strlit "a",word4)]end.
Example link_dispatch k:Yegr k=Yegs k++[link_value k] /\List.length(Yegx k)=List.length(Yegs k) /\ FLOOKUP Yi(Yegi k)=Some(Yegx k++[(Yegw k,One)],(Yegv k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma Yegy {F} k(s:state 64 F)args ls rt b:code s=Yi ->Ya s(source_slot k)b ->YN(Yegl k)(Yegi k)args ->QJ.entry_call s(Yegi k)args(Yegv k)ls rt ->Ya(set_locals ls(dec_clock s))(Yegw k)(Yegu k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A&L&Fn).
assert(Args:Yegr k=args)by(destruct k;exact(proj2 Call)).
rewrite<-Args,A in Ent;refine(Yegq s(Yegi k)(Yegs k)(link_value k)_(Yegx k)_ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value Yegu Yegt eval OPT_MMAP];unfold Ya in H;rewrite H;reflexivity.
Qed.
End Qb1e.
Module Qb1f.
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
Import QaX Qc7 QG QWf QIu QcC Qaq QaW QY QIJ Qb1c Qb1e Qo7.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition Yegz stage:=match stage with public_stage=>Y2L|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition Yeh0 stage:=match stage with emitter_stage=>Y5s|_=>YCG end.
Definition Yeh1 stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[Yegz stage]end.
Definition Yeh2 stage(p:prog 64):=match stage,p with|public_stage,DecCall _ _ f[] (DecCall k _ g _(DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters") |curve_stage,DecCall k _ f _(Seq _(DecCall d _ g[_;panLang.RStruct(Const w::_)]_))=>bool_decide(w=n2w 13822214165235122497/\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt") |emitter_stage,Seq(If _(DecCall k _ f[RField i(Var Local x)]_)_)_=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3/\x=strlit "a") |_,_=>false end.
Definition Yeh3 stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k)) (match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition Yeh4 stage(p:prog 64):=match p with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=Yegi(Yegz stage))&&negb(existsb(fun k=>Yegj k p)(Yeh1 stage)) |_=>false end.
Example stage_origins stage:let entry:=Yeh2 stage in let name:=Yegi(Yegz stage)in forallb(Yrn entry(fun f=>bool_decide(f=name)))(functions guestAst)=true/\ forallb(YaF(Yip entry(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaF(Yeh4 stage)(Yeh3 stage))(functions guestAst)=true/\ excludes_site(Yeh4 stage)(Yeh3 stage)(Yeh0 stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:YeM(Yegj k)QG.entry_call=[Yegl k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem Yeh5 {F} stage(start r u:state 64 F):code start=Yi ->reached QG.entry_call start(Yeh0 stage)r ->reached(Yeh0 stage)r(Yegv(Yegz stage))u ->exists k t args ls rt,List.In k(Yeh1 stage) /\reached(Yeh0 stage)r(Yegl k)t/\ YN(Yegl k)(Yegi k)args/\QJ.entry_call t(Yegi k)args(Yegv k)ls rt/\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(YJ _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D&Parents&Closed&Safe).
destruct(Ygi(Yeh2 stage)(fun _=>false)(fun f=>bool_decide(f=Yegi(Yegz stage)))D Parents(Yeh0 stage)r u(Yegv(Yegz stage))Cr ltac:(destruct stage;reflexivity)ltac:(destruct stage;reflexivity)R ltac:(destruct stage;reflexivity))as(p&t&At&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(YaU _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>Yegj k p)(Yeh1 stage)=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[Yeh4]in Good;assert(E:bool_decide(Yegi(Yegz stage)=Yegi(Yegz stage))=true)by(apply bool_decide_spec;reflexivity);rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k&K&Tag).
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Root At)Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[Yeh1 Yegz]in K;repeat destruct K as[<-|K];auto;contradiction.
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
Import QG QJ Qaf QN QT Qad QU QFo.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qea Qdr Qc7 QG QWf QIu QY QIJ Qb1c Qo7 Qb1e Qb1f Qaa.
Definition Yeh6 {F}(s:state 64 F)key low size:=exists b,Ya s key b/\low<=w2n b/\w2n b+size<=w2n Yy.
Lemma Yeh7 {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s YbJE u ->Yeh6 u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(Yeh5 public_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(Yegn start s st low C Root Floor Site)as(b&Hb&Lo&Hi).
pose proof(Yegy Y2L st args ls rt b(YJ _ _(YJ _ _ C _ _ Root)_ _ Site)Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite Yo by(pose proof(w2n_lt Yy);lia);lia].
Qed.
Lemma Yeh8 {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s Y5s u ->Yeh6 u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(Yeh5 curve_stage start s u C Root At)as(k&st&args&ls&rt& [<-|[]] &Site&Call&Ent& ->).
destruct(Yego public_curve start s st C Root Site)as(pk&P&Same).
destruct(Yeh7 start s pk low C Root Floor P)as(b&Hb&Lo&Hi).
assert(H:Ya st(source_slot public_curve)b)by(unfold Ya;rewrite Same;exact Hb).
exists b;split;[exact(Yegy public_curve st args ls rt b(YJ _ _(YJ _ _ C _ _ Root)_ _ Site)H Call Ent)|auto].
Qed.
Theorem Yeh9 {F}(start s en u:state 64 F)low:code start=Yi ->reached QG.entry_call start YCG s ->Ykg(Ylf low)s ->reached YCG s Y5s en ->reached Y5s en YdNT u ->Yeh6 u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(Yeh5 emitter_stage start en u C Full At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(Yego k start s st C Root Caller)as(orig&O&Same).
destruct K as[<-|[<-|[]]];destruct(Yeh8 start s orig low C Root Floor O)as(b&Hb&Lo&Hi).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(Yegy emit_x st args ls rt b(YJ _ _(YJ _ _ C _ _ Full)_ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(Yegy emit_y st args ls rt b(YJ _ _(YJ _ _ C _ _ Full)_ _ Site)H Call Ent)|rewrite Yo by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End Qb1g.
Module Qb1h.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT Qb1Z QIu Qb1a Qeq Qdr Qea Qb1b QQ Qeg Qayi Qac Qb1N Qaf QJ QJs Qb1g QFo Qo7 QY QWf Qb1P QG Qdo Qae Qx8 Qad.
Open Scope N_scope.
Theorem YehA {F}(start s pk:state 64 F)hp a ws:mapped start ->reached QG.entry_call start sender_body s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yib=Some(ValWord ws)) ->reached YCG s YbJE pk ->YefP pk a.
Proof.
intros Map Seen Heap(Below&Limit)Workspace Stable Public en t rv At Run.
assert(Call:reached QG.entry_call start YCG s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(YJ _ _(proj1 Map)_ _ Call)as Code.
assert(Floor:Ykg(Ylf(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s Y5s en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(YeS1 en t a rv(path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeT0 start v z ws a res Map(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _(reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt Yy)as Fit.
split;[|split;[|split]];intros e E.
+destruct(Yegf start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(YegX true start s e(w2n a+8)(proj1 Map)Call Floor Path)as(dst&Out&Low&High).
destruct(YpQ(YegU true)YCG s e mul2(w2n a+8)multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))as(cap&Ptr&Gap&Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+destruct(YegX false start s e(w2n a+8)(proj1 Map)Call Floor(reached_trans _ _ _ _ _ _ Curve E))as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
+destruct(Yeh9 start s en e(w2n a+8)(proj1 Map)Call Floor Curve E)as(dst&Out&Low&High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qb1h.
Module Q53.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU Qeq Qan Qb1W Qcr QQ Qac Qai Qb1N QJ QFo Qb1h QY Qb1L QWf Qb1P Qb1O QG Qae Qx8 Qad.
Open Scope N_scope.
Theorem YehB {F}(start s t:state 64 F)lower hp sender a ws:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCG,s)=(None,t) ->lower<=clock t ->Ya s(strlit "sender")sender ->Yn s hp ->w2n sender+20<=w2n hp<=w2n Yy ->w2n YG<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a -> (forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yib=Some(ValWord ws)) ->Yn t hp/\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap(Room&Limit)Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(YefV s t sender(proj1 Ms)Sender Run)as(en&last&rv&tx&cid&At&Body&Tx&Id&Out&EnterG&EnterM&ExitM&ExitG).
pose proof(YefH start s Map Base Seen)as Layout.
assert(EnLayout:Yb6 en Yc1 Yc0 YG).
{ unfold Yb6 in*;rewrite EnterG;exact Layout. }
assert(EnHeap:Yn en hp)by(unfold Yn;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n Yy)by lia.
assert(Regions:forall pk,reached YbJD en YbJE pk ->YefN pk a/\YefO pk a/\YefP pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+exact(YefX start s t pk lower hp a Map Base Releases Saved Seen Run Time Heap(proj1 Older)Limit Public).
+split.
*exact(YegC start s pk hp a Map Base Seen Heap Older Above Public).
*exact(YehA start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(YefR en last tx cid hp sender _ _ _ a rv(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast&Cell).
split.
- unfold Yn;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Q53.
Module Q7P.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qag Qeq QaW Qa7 QcS Qbg Qdh Qaf QJ QI0 QY QN QG Qx8.
Open Scope N_scope.
Local Example sender_after_state_init:forallb(cut_entry Yea YeSM YOX)(functions guestAst)=true/\ Yfu Yea YeSM YOX QG.entry_call=true/\ Yfu Yea YeSM YOX sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YehC input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sender_body s ->exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs/\ forall p v,reached sender_body s p v ->FLOOKUP(globals v)Yib=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed&Scan&Target).
destruct(Yfz _ _ _ Closed _ _ _ _ Code Scan Target At)as(q&st&Marker&Visit&Tail).
pose proof(Yc3 Yea _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycr9 input ctxt s0 k st D Visit)as(bs&ws&Block&Workspace&Floor).
pose proof(YJ _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ st _ s Ct(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(Yai _ _ workspace_table_checked YeH st p v Ct eq_refl(reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Q7P.
Module Q54.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE Qwq Qeu QdB Qe3 Qf5 QQ QN QJ Qae QbO QbG QaT Qau Qat Qas Qcq Qab Qad QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QkK Qel Qauc Qiy Qb2 QjQ.
Import Qvz Qo0 Qa8.
Lemma YehD {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:let builder:=BuilderKeyBuffer buf in mapped en ->Ya3 en bs pl rows n bo arr tx log builder ->YcW en hp directory segments records zones ->Ymr en hp bs pl rows n bo arr tx log builder segments records zones ->Yrr en bs pl rows n bo arr tx log builder buf segments records zones ->Yw3 directory records zones floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->YcW last top directory segments records zones/\ Ymr last top bs pl rows n bo arr tx log builder segments records zones/\ Yrr last bs pl rows n bo arr tx log builder buf segments records zones/\ forall b len,YeK en hp directory segments records zones b len ->forall a,YC b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0&_&_&H&_&_&BsTx&TxEnd&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,YeK en hp directory segments records zones b len ->forall a,YC b len a ->memory last a=memory en a).
{ intros b len Piece a[Lo Hi].
pose proof(Yvw en hp directory segments records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Yn1 en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(Yp8 en last hp top directory segments segments records zones Dir M Dom Byte Top(proj1 Span)(or_introl eq_refl) (Names _(or_intror(or_intror(or_introl eq_refl))))Pieces).
- split.
+refine(proj1(YeBd en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones Snap(Y5w _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
*split;[exact Dom|intros a Cell;unfold YC in Cell;apply Keep;lia].
*split;[exact Dom|intros a Cell;unfold YC in Cell;apply Keep;lia].
*intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Ydo en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbC;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YC in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
+split.
*exact(YeD1 en last bs pl rows n bo arr tx log builder hp top buf segments records zones Group(proj1 Dir)Top A Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Keep(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ix).
*exact Pieces.
Qed.
Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:let builder:=BuilderKeyBuffer buf in mapped en ->Ya3 en bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(YehD en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&_).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj(N.le_trans _ _ _ Bound(proj1 Span))Regions))))).
Qed.
Lemma YehE {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:let builder:=BuilderKeyBuffer buf in mapped en ->Ya3 en bs pl rows n bo arr tx log builder ->YgD en bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->YgD last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(YehD en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeDS en last h top directory seg seg rec zones ceiling index Dir Reads Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf8 en last h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydo en h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia.
Qed.
End Q54.
Module Q6H.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QiP QfT Qci Qar Qai QG QJ QQ Qav Qae Qad.
Open Scope N_scope.
Local Opaque Yi.
Import Qx8.
Definition YehF(p:prog 64):=match p with|DecCall k One f[Const w]_=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24) |_=>false end.
Local Example sender_alloc_closed:forallb(YaF YehF YmW)(functions guestAst)=true/\ forallb(YaF YehF YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YehG {F}(start alloc:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YEf alloc ->lower<=clock alloc ->Yn alloc hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C&I).
assert(A:YZ alloc).
{ refine(Yli YehF start alloc YEf lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
End Q6H.
Module QUb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ Qae QaT Qau Qat Qas Qcq Qab QU Qad Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Q53 Q7P Qx8 QWf Qa2 ProtectedGlobal Qaw Q54 Qb2 QhX Qbj Qcw QT.
Definition Ynx(extra:word 64->N->Prop) (key:word 64)b len:=extra b len \/(b=key/\ len=24).
Lemma YehH extra key:aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(Ynx extra key)key.
Proof.
intros Al Fit;split;[lia|intros a(j&J& ->);exists key,24;split;[right;auto|]].
unfold YC;rewrite(YoB key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YCG=true/\ globals_check(Yag false)(preserves_key(Yag false)24)YCG=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example sender_globals:globals_check(strlit "bs")(preserves_key(strlit "bs")24)YCG=true/\ globals_check(strlit "ts")(preserves_key(strlit "ts")24)YCG=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YCG,s)=(None,t) ->lower<=clock t ->reached QG.entry_call start YEf alloc ->Yn alloc key ->Yn s hp ->Ya s(strlit "sender")key ->aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yy ->memory s=memory alloc ->globals s=globals alloc|+ (strlit "heap_ptr",ValWord hp) ->forall bs pl rows n bo arr tx log buf extra,w2n YG<=w2n bs ->YcK bs pl rows n bo arr tx log buf extra alloc ->query_owned(Ynx extra key)key/\ YcK bs pl rows n bo arr tx log buf(Ynx extra key)t/\ w2n bs+80<=w2n key/\ (forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\ forall cell directory floor,w2n bs<=floor ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space&Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group&_).
pose proof Group as(h&old&fresh&Ptr&_&_&BsTx&TxKey&Bs&Ts&_).
unfold Yn in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(YehC input ctxt s0 k s D At)as(bs' &ws&Name&Low&Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yn t hp/\memory t a=memory alloc a).
{ intros a L E;destruct(YehB start s t lower hp key a ws M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End&W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbj.reached_byte_order _ _ _ _ At);symmetry;exact(Qbj.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];first[rewrite(globals_check_sound _ _(YbK _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbK _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbK _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbK _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:Ya3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yd3P alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))). }
split;[exact(YehH extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(YefC alloc t bs pl rows n bo arr tx log buf extra(Ynx extra key)key hp Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YG)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End QUb.
Module Q7f.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import QaM Qdu Qhl QagY Qoy Qbo Qa5 Qhf QbL.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Import Qb1H.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma YehI a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma YehJ k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->mark(DecCall k sh f args b)=false ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh/\ caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma YehK a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b/\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Q7f.
Module Q4l.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbH Qav QN QT QWD Qbp.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=if mark p then match p with DecCall _ _ f _ b=>allowed f&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_binding_spine b|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f&&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(YaF mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya5 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfB _ _ _ _ C Edge)as Cu;cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Q4l.
Module Q7Q.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QbF Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav QA4 Qhf QaM Qdu Qak QkD Qhl QTl QbL QagY QT0 QDW Qdy Qa6A Q4l.
Definition YehL high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:forallb(YaF YQc YyP)(functions guestAst)=true/\ checked_binding_spine YQc YyP Yaf=true/\ incoming_slot YQc(strlit "index")Yaf=true/\ forall high,incoming_slot(YdTY(YehL high))(strlit "index")Yb4=true.
Proof. repeat split;try(vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma YehM {F} high(s u:state 64 F):code s=Yi ->reached Yb4 s(Store(YR6 high)(YXi high))u ->FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=YehL high).
assert(K:YdTX k(Store(YR6 high)(YXi high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin&Closed&Check&_).
destruct(YdJg _ _ _ _ _ Origin C At K)as(p&x&Parent&Edge&Seen).
pose proof(YWj _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(Yazw _ _ _ _ _ _ Way(proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn[YdTY]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Q7Q.
Module Q3N.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QaW QJk QG QP0 QMB QnM.
Example receipt_allocation_unique_check:forallb(YaF YdVi YZ9)(functions guestAst)=true/\ YeM(fun p=>negb(separated YdVi YZ9 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YehN {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start Yul s ->reached QG.entry_call start Yul t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed&Static).
exact(YdZK _ _ Closed QG.entry_call start Yul s t C Static eq_refl A B).
Qed.
End Q3N.
Module Q8j.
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
Import QVe QbY QnM QaX QbP QaR.
Open Scope N_scope.
Import QoW QbH QagY Q4l QnM QaXJ.
Import extra.
Import Qb1H QbF Q3N Qsi Qsq.
Definition YehO(high:bool):= [seq_second;seq_second;binding_tail]++(if high then[seq_second]else[]).
Definition YehP(high:bool):=if high then Seq(Y1l true)Yuf else Yche.
Example encoded_parent_checks:forall high,YqC(Yees high)(YehP high) /\ unique_route(YehO high)(YJ9[seq_first](Yees high))Yaf(YehP high) /\ slot_route(strlit "index")(YehO high)Yaf=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.
Theorem YehQ {F} high(start u pub:state 64 F)count:mapped start ->reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->reached QG.entry_call start(Y1l high)u ->exists j,Ya u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent&Route&Slot).
assert(On:Yees high(Y1l high)=true)by(destruct high;reflexivity).
destruct(YkT _ _ _ _ _ Parent(proj1 M)At On)as(x&Seen&Edge).
destruct(YeW _ _ _ _ start x Route(proj1 M)Seen)as(en&Entry&Path).
pose proof(Ym5 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(YcpH start en M Entry)as(init&head&j&ls&rv&last&Visit&Past&Guard&Id&Cap&Rest).
destruct(YcpL start init M Visit)as(pub2&Pub2&_&Same).
pose proof(YehN start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold Ya;rewrite Keep;exact Id|].
apply(YcpK start init head j count M Visit Past);[unfold Ya;rewrite Same;exact Count|exact Guard].
Qed.
End Q8j.
Module Q70.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import QaM Qdu Qhl QagY Qoy Qbo Qa5 Qhf QbL.
Local Abbreviation body:=(before_mark YnP(Ydn false)).
Import Qb1H Qmt Q7f.
Lemma YehR {F}(m enc:state 64 F):evaluate(YbEL,m)=(None,enc) ->memory enc=memory m/\ forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold YbEL in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as<-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Q70.
Module QRK.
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
Import QaM.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=if early p then Some p else if late p then None else match p with|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma YehS p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn[first_before];rewrite H;reflexivity. Qed.
Theorem Yw0 {F} target(last:state 64 F)p s q:caller_path late target last p s ->first_before p=Some q ->exists u,caller_path early q u p s/\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn[first_before];intro Found.
- rewrite(YehS target H)in Found;destruct(early target)eqn:Hit.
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
Lemma YRz {F} mark target(u s:state 64 F)key sh f args tail:mark(DecCall key sh f args tail)=false ->caller_path mark target u(DecCall key sh f args tail)s ->exists pc ls rt val z,QJ.entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let bound:=set_var key val(set_locals(locals s)z)in child_run(DecCall key sh f args tail)s tail bound/\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End QRK.
Module Qb1i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qab QN QT Qad.
Open Scope N_scope.
Import Qiz.
Import QbO Qa8 Qau QaT Qbh Qbl Q2B QcA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qay QG2 Qgt Qbh QcA.
Lemma YehT {F}(s:state 64 F)hp bs pl rows n bo arr dst:sourceBase<=w2n bs ->YsG s bs ->w2n(YD bs)<=w2n dst ->Yeet s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start&End&Records)Bound log buf items Group Rows q In b len Seg[Lo Hi].
destruct(Yclk s bs(YD bs)(block_rows++[YaJ])(Yab bs(n2w 80))ltac:(lia)Ycli Records)as(initial&Bind&Ordered).
assert(Eq:items=initial).
{ apply(Yvv s hp(YD bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(Yclm s _ _ _ item Ordered Member)as(stop&_&Max&Ready).
exact(Ycla s stop _ item Ready Max). }
subst items;destruct(Yclm s _ _ _ q Ordered In)as(stop&_&Max&Ready).
destruct(Ydo s stop q b len Ready Seg);lia.
Qed.
End Qb1i.
Module Qhj.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qau Qd6 QnE Ql0 Qa8 Qat QJ Qab QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QDs Qbh QbO Qbl Qay QbL.
Import Parameters.
Definition Ydl(bo req:word 64):=w2n req+128-w2n bo.
Definition YNi owns(bo req b:word 64)(bytes:N):Prop:=owns b bytes \/(b=bo/\bytes=Ydl bo req).
Definition YehU(bo req:word 64)(items:list table_instance):=forall q,List.In q items ->forall b bytes,YV q b bytes ->YU bo(Ydl bo req)b bytes.
Lemma YehV {F}(s:state 64 F)hp owns items bo req:Yd6 s hp owns items ->YehU bo req items ->Yd6 s hp(YNi owns bo req)items.
Proof.
intros(G&Peers)Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R&Apart);split;[exact R|].
intros base len b n[Old|[-> ->]]Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.
Import QaT QoN.
Lemma YehW {F}(s:state 64 F)lo hi items bo req:ordered_instances s lo hi items ->w2n hi<=w2n bo \/ (w2n bo<=w2n req/\w2n req+128<=w2n lo) ->YehU bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(Yclm s hi items lo q Ordered In)as(stop&Min&Max&Ready).
destruct(Ydo s stop q b len Ready Seg).
unfold YU,Ydl;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.
Lemma YehX bo req old fresh:YehU bo req old ->YehU bo req fresh ->YehU bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End Qhj.
Module QS1.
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
Import QDs Qau Qa8 QcP QbG Qa0 Qbh Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFO Qhj.
Definition YHM {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=forall hp old fresh,List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->YehU bo arr(old++fresh).
End QS1.
Module Q8k.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE Qeu QdB Qe3 QQ QN QJ Qae Qbh QbC QcA Qdi QbG Qa0 QaT QcP Qbl QdQ Qau Qat Qas Qcq Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QkK.
Import QS1 Qhj QoN Qa8.
Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YHM s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ YHM t bs pl rows n bo arr tx log builder/\ forall extra,YcK bs pl rows n bo arr tx log buf extra s ->YcK bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:Yn t hp)by(unfold Yn;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Gr':Yd6 t hp owns(old++fresh)).
{ apply(Yyc s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a I Seg[Lo End];pose proof(Sep r I b len Seg).
unfold YU,Ydl in*;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(YaV t bs)(block_rows++[YaJ])os ->List.Forall2(YaV t tx)tx_rows fs ->Yd6 t top owns(os++fs) ->old=os/\fresh=fs).
{ intros top os fs B T G;exact(YqU t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:Ya3 t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra(_&Size&Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold Yn in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh(proj1 Dir)Bl Tr Gr). }
exists hp,parts,records,zones;split.
+refine(Yp8 s t hp hp directory parts parts records zones Dir M Dom Byte Top(N.le_refl _)(or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_).
intros b len Piece a[Lo End];pose proof(Yvw s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);apply Keep;lia.
+split.
*destruct Snap as(os&fs&B&T&G&OldSep).
destruct(YqU s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
*split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold Yn in H;rewrite Top in H;injection H as<-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base&W&Wide&Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(Yf8 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte _).
intros b len a Seg[Lo End];pose proof(Yt3 s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Q8k.
Module Q8I.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qe3 QQ QG QN QJ QY QaT Qau Qas Qcq Qaa QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT.
Import Qsq Q7f QaM ProtectedGlobal Qak QEm.
Import Q8k QTB Q8j Q6V Qsi QS1 Qx4 QnM Qkp.
Local Abbreviation mark:=(Yfv "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yche st ->caller_path mark YEf alloc Yche st ->reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yl st bo 24=Word txs ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->YHM st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ya3 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->Ya3 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\ forall extra,YcK bs pl rows n bo arr tx log buf extra st ->YcK bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Yche with(Seq(Y1l false)(Seq(Y1l true)Yuf))in Path.
destruct(YehI _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(YehI _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(Y1l false)st)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YehQ false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeSK start st M B At))as(bytes&len&Enc).
assert(L:w2n(Ym7 txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(Yzx txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(H:w2n(Ym7 txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(Yzx txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Ym7 txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(Ychj st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start Yuf v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y9x _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ AtA),<-(Qbj.reached_byte_order _ _ _ _ AtV);exact Bv)Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Q8I.
Module Q8J.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qe3 Qai QQ QG QN QJ Qae QaT Qau Qas Qcq Qab Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QJz Qx8 QT.
Import Q6C Qsq Q70 Q7f QRK QaM Qmt Qoy Qar Qb2 QwH ProtectedGlobal Qa2 Qak QEm.
Local Abbreviation body:=(Ydn false).
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Definition YehY:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)YehY=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body m ->lower<=clock m ->caller_path mark YEf alloc body m ->exists st,caller_path mark YEf alloc Yche st/\ reached QG.entry_call start Yche st/\ mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\ forall hp,Yn m hp -> (forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\ forall bs pl rows n bo arr tx log buf cell directory floor,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->Ya3 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\ forall extra,YcK bs pl rows n bo arr tx log buf extra m ->YcK bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbEL YbEM)in Path.
destruct(YehI _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change YbEM with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction") [Var Local(strlit "tx")]Yche)in Tail.
destruct(YRz mark YEf alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Yche eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YI _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key YehY ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbN key _(YbK key 24)encoder(All key In) (set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(YehR m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YI _ _ _ _ Run Me)|split;[apply Names;cbn[YehY List.In];tauto|]].
intros hp Hp.
destruct(YeYH start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(YehR m enc Index)as(Mem&Gl).
assert(Ae:YaI enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaI;rewrite !Gl by discriminate;auto. }
destruct(Ychd(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)ltac:(intros key In;apply Names;cbn[YehY List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(Y2a m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Q8J.
Module Qb1j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qb8 Qai1 QJ QN QT Qab Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 QaoJ Qd1 QcY QaoH.
Theorem YehZ input ctxt s0 k b sys lower ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n ws/\ w2n ws+8<=w2n bs/\ exists nib,FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib) /\ w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(Ydsy input ctxt s0 k sys lower D Sys Cut U P)as(first&hp&owner&lo&hi&base&row&Site&_&_&Layout&Order).
pose proof(Yfo start b first(evaluate_decls_functions _ guestAst s0 D)B Site)as<-.
destruct Layout as(_&_&Front&Earlier&_&W&Registered&G&_).
rewrite Ws in W;injection W as<-. rewrite Bs in G;injection G as<-.
destruct Registered as(_&_&_&Scratch&_).
split;[lia|split;[exact(proj1 Order)|]].
destruct(Ydsv input ctxt s0 k sys lower D Sys Cut U P)as(b0&hp0&ws0&bs0&bo&item&Site0&Path&H&Limit&Bs0&Older&Work&Cache&Rest).
destruct Work as(_&_&_&nib&Nib&_).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qb1j.
Module Qb1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QG QgD QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZ6.
Import SourceSemantics.
Import QaX7 QcH Qan Qae Qad Qfm QhO QaX9 Qaa QafP QaV8 QaV9.
Theorem Yeha input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->exists hdr si pl arr n,Yn h hdr/\w2n hdr<=w2n Yy/\YcB h hdr/\Ya h(strlit "si")si/\ memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\ memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\ (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) /\w2n arr+16*n<=w2n hdr/\Yol h arr hdr n/\QaV8.Ychy h arr n pl/\ w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr/\Yya start hdr(pl+n2w 32)%w/\w2n YG<=w2n si/\Yya start hdr si/\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTf input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(YcoM input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) & (Size&arr&n&Arr&Num&Bound&Order&Fits& [Raw Ranges]) &Witness).
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yn;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqi st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|split].
+apply(YcoW st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+split;[unfold QaV8.Ychy;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
*right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;rewrite Yo by(pose proof(w2n_lt hdr);lia);lia.
*split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia|exact Order]].
Qed.
End Qb1k.
Module Qb1l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QcH Qef Qan Qai Qhf QaM QhO Qfm QaYw QaZ5 QaV8 QgX.
Theorem Yehb input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->Yn en hdr ->w2n hdr<=w2n Yy ->YcB en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 -> (0<n ->w2n YG<=w2n arr/\Yya start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yol en arr hdr n ->Ychy en arr n pl ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->Ychy fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yo;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=YmO arr j)by(unfold YmO,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor&O).
assert(Ord:Yya start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(Ycwq input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V(conj P(eq_ind_r(fun a=>memory en a=Word len)L Len))ltac:(lia)ltac:(lia)Ord Prior Saved Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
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
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaM QJ QQ QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM Qgn QZ Qaf Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QwZ Qah Qbp QaZ QaS.
Local Opaque guestAst evaluate_decls.
Import Qan QaV9 QaVG Qbg QaVl QaVp QaVo QaW7 QaW8 QaW9 Qa7 QaNG QaWR QaX7 QaYq QaV8 QafP QaZ6.
Theorem Yehc input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists si pl bs,Ya u(strlit "si")si/\memory u si=Word pl/\Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\YaK(w2n bs)(globals u) /\YLH u pl bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Yckl input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(Yckn b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YrB v(w2n fin)Yc1 Yc0 out)by(unfold YrB;change(YrB b(w2n fin)Yc1 Yc0 out);unfold YrB;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Yckp v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YclR h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yo by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yo by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
destruct(YclS db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YcwN z u _ Mz Fz Rz)as(bs&Block&Before).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(YcoM input ctxt s0 k u D Path)as(_&_&_&_&_&_&_&_&_&_&_&_&_&lo' &ws' &other&_&H&A&_).
rewrite Block in H;injection H as<-;exact A.
- apply(Y0U b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl&rows&cnt&P&C&B&G&Top& [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import QgD QaX QaZ6 QafP.
Theorem Yehd input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Ya h(strlit "si")si ->memory h si=Word pl ->exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\YaK(w2n bs)(globals h) /\YLH h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yehc input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YJ _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(Y0U st h payload bs bs Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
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
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qdh QgD Qef Qac Qan Qai Qhf QaM QaYw QaZ5 QaV8 Qcv.
Import extra.
Import Qb1k Qb1l QaV8.
Local Lemma Yehe {F}(s:state 64 F)f body params sh pc rt p:code s=Yi ->FLOOKUP Yi f=Some([(strlit "si",One)],(body,sh)) ->lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->Ya(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate]. Qed.
Import Qb1m Qgr Qag.
Theorem Yehf input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yyo h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Ygo bindings rt ->let en:=set_locals bindings(dec_clock h)in evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\YaK(w2n hdr)(globals fin) /\YLH fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ygo en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yeha input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(Yehe h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(Yehd input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yap _ _(proj1 Qgr.block_pointer_after_init)(Ygo,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycwq input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- split;[eapply Ycou;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply Yo;pose proof(w2n_lt hdr);lia).
destruct(Ycwq input ctxt s0 k _ fin hdr si pl arr n ret lower(pl+n2w 32)%w arr(n2w n)D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Arr(eq_ind_r(fun a=>memory h a=Word(n2w n))Count Off))ltac:(lia)ltac:(lia)PlOrder Prior Saved Run Time)as(P&L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(Yehb input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values Rows Prior Saved Run Time).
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
Import Ast.
Import QN QT QJ QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QgD Qef Qac Qak Qan Qai Qhf QaM QaYw QaV8.
Import extra.
Import QaV8 Qb1n Qho QaXa QaX QbH.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]YcqW Yyo Yp7.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yehg input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start Yp7 site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\YaK(w2n hdr)(globals site) /\YLH site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Yl0[seq_second]YcqW _ _ _ _ _ Yp7 h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(Yehf input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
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
Import Parameters SourceSemantics.
Import Ast.
Import Qad QN QT QU QQ Qac QG QJ Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QbH QaP QaS Qad Qcx QeE QaM Qaj QaX QU Qdc Qa2 QaY Q8E QaXZ Qcr QaXY QhT Qac.
Import extra.
Import QnX ProtectedGlobal Qan Qho QaXa Qai QBy QaJ.
Import Qah Qaw Qb1o QaV8 Qgr Qag.
Theorem Yehh input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ysa t ->YZ t/\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaK(w2n hdr)(globals t) /\YLH t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac _ _ _ D)as Base.
destruct(YeW _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached Yp7 s Ysa t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Yehg input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)At)as(si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Ptr&Low&Cap) &Rows).
destruct(YcqZ start s lower M Base Prior Saved At ltac:(pose proof(Yay _ _ _ _ To);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(YcqY start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Ym5 _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yl0[seq_second;binding_tail;seq_second;seq_second]YcqT _ _ _ _ _ Ysa s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAC _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb6 b Yc1 Yc0 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa2.YbK(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.YbK(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(YcqQ b u(loc "hdr")(loc "bh")next fp sp Yc1 Yc0 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YcqT YcqS Ysa)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(Ygp _ YcqK _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaI;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)Yp7 _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(Y0U s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1p.
Module Qb1q.
Import QbH.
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
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QbH QaP QaD QaM QaX QU Q8E.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QaZ6 Qaf QafP QaYr Qgu QaX7 Qb1o Qho.
Local Lemma prior_input_slot {F} (start:state 64 F)ds mark base goal t si:unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=Yi ->reached QG.entry_call start goal t ->Ya t(strlit "si")si ->exists b,reached QG.entry_call start base b/\Ya b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(YeW _ _ _ _ _ _ U C Hit)as(b&R&Steps).
exists b;split;[exact R|];unfold Ya in Si|-*;rewrite<- (Ym5 _ _ _ _ _ _ _ U Frame(YJ _ _ C _ _ R)Steps);exact Si.
Qed.
Theorem Yehi input ctxt s0 k s si:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny s ->Ya s(strlit "si")si ->Yif start si.
Proof.
intros D start R S;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1(proj2 count_validation_path))eq_refl C R S)as(v&V&Sv).
destruct(prior_input_slot _ _ _ _ _ _ _(proj1 allocated_hash_route)eq_refl C V Sv)as(a&A&Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h&H&Sh).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&Reach&Route).
destruct(YcoO input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YJ _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&_&_&_&_&Loc).
destruct(YcwO input ctxt s0 k st D Reach)as(ptr&pl&last&bs&Digit&Ptr&Rest).
unfold Ya in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as<-;exact Digit.
Qed.
End Qb1q.
Module Qb1r.
Import Qan QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QbH QaP QaS QaD Qcx QeE QaM Qaj QcZ QaX QU Q8E QaXY Qac.
Import extra.
Import Qag QnX ProtectedGlobal.
Import Qai Qah Qb1p QaV8.
Import SourceSemantics.
Import Qgr Qag.
Theorem Yehj input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Yny s ->YZ s/\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory s si=Word pl/\YaK(w2n hdr)(globals s) /\YLH s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached Ysa b Yny s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(Yehh input ctxt s0 k b lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ To);lia)V)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Hp&Low&High) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(Ym5 _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yl0[seq_second;seq_second;seq_second] (YkZ "validate_header")_ _ _ _ _ Yny b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yak b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:YcqD entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(YcqL entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkZ "validate_header")YcqP Yny)by(exact(proj2 U)).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(Ygp no_reads YhH _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaI;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)Ysa _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(Y0U b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qb1r.
Module Qd3.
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
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import QaP QaD QaM QaX QU Q8E.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QaZ6 Qb1o Qho Qb1q QbX Qd1 QcY.
Definition Ybd {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem Yehk input ctxt s0 k s si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yny s ->Ya s(strlit "si")si ->w2n si+96<=w2n pl ->Ybd start pl.
Proof.
intros D start Root S Gap.
pose proof(Yehi input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1(proj2 count_validation_path))C Root)as(v&V&_).
destruct(YeW _ _ _ _ _ _(proj1 allocated_hash_route)C V)as(a&A&_).
destruct(YeW _ _ _ _ _ _ header_hash_binding_route C A)as(h&H&_).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C H)as(st&At&_).
destruct(Y75 input ctxt s0 k st D At)as(hp&ws&bs&item&_&_&_&_&_& (_&_& (digits&Hp&_) &_) &_&Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qd3.
Module Qb1s.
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
Import QN QT QU QQ Qac QG QJ Qak QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaS QaD QaM QaX QU Q8E Qac.
Import extra.
Import Qag QnX ProtectedGlobal.
Import Qai Qah QaV8.
Import SourceSemantics.
Import Qdm Qb1q Qb1r QiR QaZ9 QaY2 Qim QlG Qaw Qd3 Qgr Qag.
Theorem Yehl input ctxt s0 k out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock out ->reached QG.entry_call start YoD out ->exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory out si=Word pl/\YaK(w2n hdr)(globals out) /\YLH out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(YeW _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&q&t& [= <-] &Edge&_& <-).
assert(Next:reached Yny s YoD t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(Yehj input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ Next);lia)Visit)as((hp&fp&sp&P&O) &si&pl&hdr&Block&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ycwz start s Yny M(Yac _ _ _ D) (YHh _ _ D)eq_refl Visit)as(ws&HpW&W).
pose proof(Yehi input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrH start s M(Yac _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YIV,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbM _ _ _ _ _ Normal Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxR,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxR en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Normal)]]. }
pose proof(YctE start en ws M At W)as Writes.
destruct(YcrD en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)Yny _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(Yehk input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(Y0U s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1s.
Module Qb1t.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ Qbx QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan QaJ QaD QiM Qh9 Qia Qbo Qcx QeE Qbx Qda Qdb Qb1s QaV8 Qd3 Qgr Qag.
Theorem Yehm input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yzy t ->exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaK(w2n hdr)(globals t) /\YLH t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Root)as(s&Site&Path).
pose proof(YdH _ _ _ _ _ Path)as At.
destruct(Yehl input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ At);lia)Site)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctI start s lower M(Yac _ _ _ D)Prior Saved Site ltac:(pose proof(Yay _ _ _ _ At);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y49)YoD s Yzy t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavI,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y49(YkZ "execute_block")YavH Yzy)by(exact(proj2(proj2 U))).
rewrite(Ym5 _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavF _ _ _ _ _ Alloc);reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(YcpW s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)YoD _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yps _(YsV _)_(YbJj _) (before_mark(YkZ "execute_block")YoD)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+apply(Y0U s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1t.
Module Qb1u.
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
Import QcC Qav QbY Qc9 Qdc QaD QaS QaJ QaXL Qh9 Qb1t QaV8 QaX Qai Qan Qah.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yi8 en ->exists u,reached QG.entry_call start Yo6 u/\ clock en<=clock u/\globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Ygi YcpX Ymt YcpY Decl Parents QG.entry_call start en Yi8(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU YcpZ(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycpa p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[apply(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi8,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Import Qd3.
Theorem Yehn input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock en ->reached QG.entry_call start Yi8 en ->exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory en si=Word pl/\YaK(w2n hdr)(globals en) /\YLH en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c&Call&Time&G&Mem&_&S).
destruct(YeW _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(Yehm input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(Y0U c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qb1u.
Module Qb1v.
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
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaS Qcb Qef Qdb QaXM QaM QaX QU.
Import extra.
Import ProtectedGlobal.
Import Qai QaV8.
Import SourceSemantics.
Import Qbe Qb1u QaXM Qd3.
Theorem Yeho input ctxt s0 k out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock out ->reached QG.entry_call start Yas out ->exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\w2n YG<=w2n pl/\Ya out(strlit "pl")pl/\Ya out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr/\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\YaK(w2n hdr)(globals out) /\YLH out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 count_read_path)C Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yi8 en Yas v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(Yehn input ctxt s0 k en lower D Prior Saved ltac:(pose proof(Yay _ _ _ _ Path);lia)Entry)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&Rows).
pose proof Rows as(_&arr&n&A&Count&Bound&More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(w& ->);destruct(YMK en(strlit "si")0 w V)as(p&P&W);unfold Ya in P;rewrite Si in P;injection P as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(w& ->);destruct(YMK _(strlit "pl")40 w V)as(p&P&W);unfold Ya in P;cbn[locals set_var set_locals]in P;rewrite FLOOKUP_UPDATE in P;injection P as<-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as<- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qb1v.
Module Qb1w.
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
Import Qad QN QT QU QQ Qac QG QJ QaA Qar.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QPK QaP QaS Qaa Qad Qcb Qdb QaM QaX QU Qac.
Import extra.
Import Qag QnX ProtectedGlobal.
Import Qai Qah QaV8.
Import SourceSemantics.
Import Qb1v QPK Qci Qai QBy Qtb QaXK QaZD Qaw.
Definition Yehp:=YJ9[binding_tail;seq_second]YcpN.
Example cleared_output_route:unique_route[seq_second;seq_second]Yehp Yas YsO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qd3 Qgr Qag.
Theorem Yehq input ctxt s0 k last lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->reached QG.entry_call start YsO last ->exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\w2n YG<=w2n pl/\Ya last(strlit "pl")pl/\Ya last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals last) /\YLH last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ cleared_output_route(proj1 M)Root)as(s&Begin&q&a& [= <-] &Ea&q2&b& [= <-] &Eb&_& <-).
assert(Path:reached Yas s YsO b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _ Path);lia).
destruct(Yeho input ctxt s0 k s lower D Prior Saved Time Begin)as(pl&hdr&arr&n&Block&Nibble&PlLow&Pl&Ntx&Arr&Count&Bound& (old&Ptr&Low&High) &Rows).
assert(A:YZ s).
{ refine(Yli Yim start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M(Yac _ _ _ D)Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo&fp&sp&P&O);rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(YtK,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yqw,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YI _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(YcpM a b bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Clear)).
destruct(YcxB s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' &_&Keep).
assert(Loc:locals b=locals a)by(destruct(YbM _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)Yas _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Pl';exact Pl|split;[unfold Ya;rewrite Loc,(YavF _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+exists(Yab bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+apply(Y0U s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End Qb1w.
Module Qb1x.
Import QbH.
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
Import QVe QbY QaX QaR.
Open Scope N_scope.
Import Qdy QbH QaP QaS Qaa Qcb QaD QaZ QaM QaX.
Import extra.
Import ProtectedGlobal.
Import SourceSemantics.
Import QBy Qtb QiI QaY3 QaP QhF QaN Qdz.
Definition Yehr:=spine_route(YkZ "bal_init")YsO.
Example reflected_builder_route:unique_route Yehr(YkZ "bal_init")YsO Yv1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yehs ds p:=forall F(s t:state 64 F)bo frame,unique_route ds(YkZ "bal_init")p Yv1 ->follows_route ds p s Yv1 t ->mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaK(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaK(w2n bo+88)(globals t) /\holds frame(memory t).
Local Lemma Yeht ds q off value:q<>Store(YfH(strlit "bo")off)value ->off<88 ->Yehs ds q ->Yehs(seq_second::ds)(Seq(Store(YfH(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
assert(W:evaluate(Store(YfH(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(Ybm _ _ _ _ W)as(_&G).
apply(IH F a t bo frame(proj2 U)Path(YI _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below).
apply(YbCJ frame bo(memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(Ys6 s a(YfH(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(YdJ _ _ _ _ Bo));[rewrite Yo;destruct Floor as(h&_&Hi&_);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma Yehu ds q key sh args k:Yehs ds q ->Yehs(binding_tail::ds)(DecCall key sh(YPp k)args q).
Proof.
intros IH F s t bo frame U(b&a& [= <-] &E&Path)M Bo Floor Below Held.
destruct(Yl0 ds(YkZ "bal_init")_ _ _ _ _ Yv1 _ _ U(proj1 M)E)as(pc&ls&rt&rv&mid&Call&Run& ->).
destruct(YctM k _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor ltac:(intros x H;specialize(Below x H);lia)Held Run)as(Floor' &Held').
pose proof(YctO k _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(YI _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem Yehv:Yehs Yehr YsO.
Proof.
assert(Stop:Yehs[]Yv1)by(intros F s t bo frame _(_& <-)_ B G _ H;auto).
repeat first[exact Stop|apply Yeht;[discriminate|vm_compute;reflexivity|]|apply(Yehu _ _ _ _ _ BlockAllocate)|apply(Yehu _ _ _ _ _ BlockList)].
Qed.
End Qb1x.
Module QAo.
Import Qan QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QQ Qac QG QJ QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QbY QaX QaJ QaR.
Open Scope N_scope.
Import QbH QaP QaS Qaa Qcb QaM QaX QU Qac.
Import extra.
Import Qag QnX ProtectedGlobal.
Import Qai Qah QaV8.
Import SourceSemantics.
Import Qai QBy Qtb Qaw QiI QaY3 QaP QhF Qb1w Qb1x Qbx QP0 Qb8 Qgd QgF Qd3 Qgr Qag.
Theorem Yehw input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yv1 t ->exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\w2n YG<=w2n pl/\Ya t(strlit "pl")pl/\Ya t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\YaK(w2n bo+88)(globals t) /\YLH t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(YeW _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Yehq input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path));lia)Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
destruct(Yehv _ s t bo(YctN(w2n hdr)(memory s))U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia)ltac:(intros addr H;reflexivity))as(Bt&Fl&Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)YsO _ _ _(proj1 Ms)eq_refl(YdH _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "pl")_ _ U eq_refl(proj1 Ms)Path);exact Pl|split].
- unfold Ya;rewrite(Ym5 _ _ _ _(strlit "ntx")_ _ U eq_refl(proj1 Ms)Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(Y0U s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]YJK Yv1 YaO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yn4 input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YaO site ->exists pl hdr(bo:word 64)n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ybd start pl/\w2n YG<=w2n pl/\Ya site(strlit "pl")pl/\Ya site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824/\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n hdr+88<=dimword 64/\YLH site pl hdr/\YUj site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ first_beacon_builder_route(proj1 M)Root)as(s&Visit&q&b& [= <-] &E&q2&u& [= <-] &Sk&_& <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Path:reached Yv1 s YaO b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _ Path);lia).
destruct(Yehw input ctxt s0 k s lower D Prior Saved Time Visit)as(pl&hdr&bo&n&Block&Nibble&PlLow&Pl&Ntx&Count&Bound&Bo&Low&Cap&Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Yctf start s lower M(Yac _ _ _ D)Prior Saved Visit Time)as A.
assert(Run:evaluate(YPn,s)=(None,b))by(inversion E;subst;assumption).
destruct(YcxE s b(w2n bo+88)Ms A Cap Run)as(Builder&lo&End&Pl' &_&Keep).
assert(Loc:locals b=locals s)by(destruct(YbM _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(Yai _ _(proj1 Qgr.block_pointer_after_init)Yv1 _ _ _(proj1 Ms)eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold Ya;rewrite Loc;exact Pl|split;[unfold Ya;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite Yo;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(Yai _ _(proj1 block_output_name_checked)Yv1 _ _ _(proj1 Ms)eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp&_&Floor&_);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(Y0U s b pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
End QAo.
Module Qb1y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaX QG.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qam Qaa.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaY3 QhF Qiq QiI Qmf QaI Qid Qb8 QeB QaT Qam Qbe Qjg QaN QaP.
Definition Yehx {F}(s t:state 64 F)key(bo:word 64)limit:= (forall j w,key<>j ->Ya s j w ->Ya t j w) /\ (forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).
Lemma Yehy {F} k key args pc ls sh(s fin t:state 64 F)value bo limit fields off:let st:=set_var key(ValWord value)(set_locals(locals s)fin)in mapped s ->Ypi s bo limit fields ->off+8<=88 ->QJ.entry_call s(YPp k)args pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->evaluate(Store(YfH(strlit "bo")off)(Var Local key),st)=(None,t) ->Yehx s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo&Fit&Floor&Fields).
destruct(YctM k s fin args pc ls sh(ValWord value)limit(YctN limit(memory s))M Entry Floor ltac:(auto)ltac:(intros a W;reflexivity)Run)as(_&Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(YctO k _ _ _ _ _ _ _(proj1 M)Entry Run)by auto;exact Bo. }
destruct(YbQ st t _(Var Local key)_ value(YdJ _ _ _ _ G)ltac:(apply YaT)Store)as(_&_&Other).
split.
- intros j w Ne H;unfold Ya;rewrite(proj1(Ybm _ _ _ _ Store)).
apply(Yat _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qb1y.
