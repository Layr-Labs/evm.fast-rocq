From Candidate Require Import ProofBatch0035 ProofBatch0077 ProofBatch0088 ProofBatch0036 ProofBatch0055 ProofBatch0040 ProofBatch0025 ProofBatch0065 ProofBatch0026 ProofBatch0021 ProofBatch0087 ProofBatch0057 ProofBatch0023 ProofBatch0034 ProofBatch0078 ProofBatch0074 ProofBatch0028 ProofBatch0054 ProofBatch0075 ProofBatch0070 ProofBatch0047 ProofBatch0056 ProofBatch0011 ProofBatch0006 ProofBatch0002 ProofBatch0003 ProofBatch0012 ProofBatch0013 ProofBatch0007 ProofBatch0000 ProofBatch0024 ProofBatch0001 ProofBatch0039 ProofBatch0014 ProofBatch0018 ProofBatch0046 ProofBatch0076 ProofBatch0069 ProofBatch0041 ProofBatch0086 ProofBatch0010 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0043 ProofBatch0052 ProofBatch0053 ProofBatch0022 ProofBatch0020 ProofBatch0044 ProofBatch0081 ProofBatch0071 ProofBatch0064 ProofBatch0058 ProofBatch0072 ProofBatch0004 ProofBatch0059 ProofBatch0008 ProofBatch0045 ProofBatch0005 ProofBatch0060 ProofBatch0068 ProofBatch0009 ProofBatch0030 ProofBatch0062 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0073 ProofBatch0061 ProofBatch0063 ProofBatch0019 ProofBatch0067 ProofBatch0079 ProofBatch0080 ProofBatch0089 ProofBatch0084 ProofBatch0082 ProofBatch0116 ProofBatch0083 ProofBatch0085 ProofBatch0101 ProofBatch0091 ProofBatch0090 ProofBatch0017 ProofBatch0092 ProofBatch0095.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations List.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.Baseline Require Submission.
From InitE Require Parameters.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
Module QcDn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QN QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QN QT.
Import extra.
Import QN QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qc0 SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 Qc0 SiteTracker QeS Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 QeS Qc0 Qqb.
Import Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qc0 Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QN QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QeS Qc0 Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 QsI Qc0 Qe0 QeS QpI QbK1 Qmv QcK Q0l Qat QaT Qa9 Q8O.
Import SiteTracker.
Import Qbe.
Import QgM Qwt.
Import QiZ Qgk.
Import QaCs QbX Qdc.
Import QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdx Qap QHK QyN.
Import QhA QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV QJ QN.
Import Qqb.
Import QgI.
Import QYL Qhl QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qa9 Qat.
Import Q9K Qas QaT.
Import QkY QZJ Qb12.
Import QhA QcG QyN QpI Qlc QcK QbK1.
Import QT QN Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qc0 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QJ QN QT QbX QEr QeS.
Open Scope N_scope.
Example valid_body_authority_kept:keeps_local(strlit "authority")Yjr&&nobind(strlit "authority")Yjr=true.
Proof. vm_compute;reflexivity. Qed.
Example valid_body_getter_args:allcalls(strlit "account_exists")Yjr=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")Yjr=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Example getter_lookups:FLOOKUP Yi(strlit "account_exists")=Some([(strlit "addr",One)],(Yh guestFn_account_exists,One)) /\ FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Import QbX QdO Qas Qab QaQ Qr5 Qbe Qb3D.
Import Qhl.
Import Qa9 Qat QaT QT QJ QN.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QaM QbF.
Import ProtectedGlobal QaH.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QN QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp.
Import Qwz QiK Qil QjF.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk.
Import Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 QT QaM QbM QSF QN QJ.
Import QbF Qbp QaT Qat Qhl QR6 Qbe Q8O.
  End QcDn.
Module QcDo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi Qaq QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QG QN QT QaH QfF QU ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QaX QG Qaq.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU QhI QbY Qab Qat QfS.
Import Qby Qa9 Qaq Qap.
Import panSem.
Import Qat Qa9 Qmv QU QJ Q8O QN QT.
Import extra.
Import QN QT Qab QJ Qat Qr8 Qjy QU Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker QeS Qke.
Import Qef.
Import Classical.
Import QJ Qaq QU QbX Qkm Qe0 QeS Qqb.
Import Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QG QN QT QU QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef Qr8.
Import QN QT QJ Qaq SiteTracker QU.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QeS Qdc QG Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 QsI Qe0 QeS QpI QbK1 Qmv QcK Qr8 Q0l Qat QaT Qa9 Q8O.
Import SiteTracker.
Import Qbe.
Import QgM Qwt.
Import QiZ Qgk.
Import QaCs QbX Qdc.
Import QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdx Qap QHK QyN.
Import QhA QhI QaM QiB QT QU Qlc QaMx QaQ QZJ QarB QgV Qaq QJ QN QG.
Import Qqb.
Import QgI.
Import QYL Qhl QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qa9 Qat.
Import Q9K Qas QaT.
Import QkY QZJ Qb12.
Import QhA QcG QyN QpI QG Qlc QcK QbK1.
Import QT QN QU Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QEr QeS Qr8 QbX QdO Qas Qab QU QaQ Qr5 Qbe Qb3D.
Import Qhl.
Import Qa9 Qat QaT Qaq QT QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qaq Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QG QaM QbF.
Import ProtectedGlobal QaH.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qa7 QN QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qr8 Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp.
Import Qwz QiK Qil QjF.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk.
Import Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import Qaq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import QG Qa7 QT QaM QbM QSF QN QJ.
Import QbF Qbp QaT Qat Qhl QR6 Qbe Q8O QcDn QeS.
Open Scope N_scope.
Definition YhiU(xs:list(exp 64)):bool:=match nth_error xs 0 with Some(Var Local k)=>bool_decide(k=strlit "authority")|_=>false end.
Example valid_body_mutation_args:forallb YhiU(allcalls(strlit "set_code")Yjr)=true/\ forallb YhiU(allcalls(strlit "increment_nonce")Yjr)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qr8.
Example mutation_lookups:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)) /\ FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YhiV {F}(hs u:state 64 F)q f xs b ls rt key:panSem.code u=Yi ->(f=strlit "set_code" \/f=strlit "increment_nonce") ->lreach Yjr hs q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->Ya hs(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros C Which Path Here Enter Auth.
pose proof(YjI _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Ygi f _ _ _ _ xs Path Here)as InA.
destruct valid_body_mutation_args as(A1&A2);destruct mutation_lookups as(L1&L2).
assert(First:YhiU xs=true).
{ destruct Which as[->| ->];rewrite forallb_forall in A1,A2;[exact(A1 xs InA)|exact(A2 xs InA)]. }
unfold YhiU in First.
destruct(nth_error xs 0)as[e|]eqn:N0 in First;[|discriminate First].
destruct e;try discriminate First;destruct v;try discriminate First.
apply bool_decide_spec in First;subst.
destruct Which as[->| ->].
- destruct(YdG u(strlit "set_code")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L1 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
- destruct(YdG u(strlit "increment_nonce")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L2 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
Qed.
End QcDo.
Module QcDp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QaM QaWh QQ Qac QeL Qab Qaf QJ Qbj Qae Qby Qak QaA QcI Qad QN QajP.
Import Parameters.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example YbF2:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Import Qa4 Qbt QaN.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhiW {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->Yj en=Yj s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite YbF2 in Run.
destruct(YTq _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-YbF2;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaG nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
destruct(YaG nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaG nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yqg in End;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yac hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 5)nonce_copy(Check key In)before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem YhiX {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(YhiW s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QcDp.
Module QcDq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ QT QcK QyN.
Import SourceSemantics Parameters.
Import Qmv.
Import QpI SiteTracker QVk.
Import Qbe Qas Qap QcDJ.
Import list.
Import pan_commonProps.
Import alignment.
Import Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QiN Qab QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import QVk QaT.
Import extra.
Import ffi.
Import QT QJ Qqb.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import lemmas.
Import Qab Qat Qjy.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qdc Qh5.
Import QlO.
Import Q0l.
Import QkY QgI.
Import QYL.
Import QVk.
Import QiF Qef Qnj QgV Qkb QiP.
Import Qa2 Qpy.
Import ProtectedGlobal.
Import QMs QKr Qhl QhA Q8O QcDi Qa7 QmZ Qha.
Import Qas5.
Import Qatg QdO QCf Qat QaT Qa9 Qb12 QaQ Qb1Z QyN Qbe Qr7 Qap.
Import QsI Qe0 SiteTracker QJ.
Import QaM QpI Qmv QT Qab Qlc QcK QcDJ.
Open Scope N_scope.
Example publish_code_set_code_only:Yfm(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))YXC=true.
Proof. vm_compute;reflexivity. Qed.
Example set_code_writer_nowarm:YLN(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
  End QcDq.
Module QcDr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QQ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal Qav.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QQ QJ QaV QoG Q8O Qav QT.
Import extra.
Import QT QQ Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc Qav.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM Qav QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qav Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QQ QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Qav Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O QoG Qlc Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI Q0l QAw QeG Qww Qa2.
Import QiB QHK QyN QaMx Qdx QZJ QcK Qb12 QhA Qf2.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs.
Import ProtectedGlobal.
Import Qr7 Qqb QaV.
Import QkY Qa7 QgI.
Import QYL QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qap.
Import QdO Qas Qab QaQ Qr5 Qb3D.
Import QbX Qbe Qhl.
Import Qa9 Qat QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qav Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp.
Import Qwz QiK Qil QjF.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qav.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qf2 Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import QaV Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal Qav.
Import QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QoG Qa7 QaM QbM QSF.
Import QbF Qbp QaT Qat Qhl QR6 Qbe Qmv QT QJ QQ Qap Qby Qab.
Import Parameters.
Import Qby Qbe.
Import ProtectedGlobal.
Import QoG Q8O.
Import SiteTracker QyN.
Import QiZ Qgk.
Import Qdx QaCs QbX Qdc QaH.
Import QhI QaM QiB Qav QT Qlc QaMx QaQ QQ QZJ QarB QgV QJ QaV.
Import Q9K QaT.
Import ProtectedGlobal.
Import QgV QcG QJs Qby Qas.
Import QhA Q8O QcDi QQ QaM QaX Qqb Qr7.
Import QiN QbX QyN QpI Qlc QcK.
Import QT Qap QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 QaV SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import QoG QaV QbFB Q8O QyN Qav QeQ QiZ Qdc QT QaM QQ Qab QJ QcDp Qby QbM0.
Open Scope N_scope.
Lemma nonce_finish {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YfrC(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
  End QcDr.
Module QcDs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv Qbo QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qbo Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q9s Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef QrV QBF.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import QVk Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO.
Import QsI Qe0 SiteTracker.
Import QpI Q0l QaT Qat Qa9 Qmv Qb1Z QaM Qf0 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx QBF QvE Qdx QkY QZJ Qb12 Qbo QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import Qap Qlc QcK Q9s.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QT Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import Q1E QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qbo Qf0 QaM Qr7.
Import Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbX Qqb QrV QBF QvE.
Import QkY Qa7 QgI.
Import QYL QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP Qap.
Import QdO Qas Qab QaQ Qr5 Qbe Qb3D.
Import Qhl.
Import Qa9 Qat QaT QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qmv Qjy.
Import QEx.
Import QR7.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import Qbo QjF QBh Qj5 QaX QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 QbM QSF.
Import QbF Qbp QaT Qat Qhl QR6 QrV Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import QvE QBF.
Import QiZ Qgk.
Import Qdx QaCs QbX Qdc QaH.
Import QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV QJ.
Import Qap Q9K Qas QaT.
Import QhA.
Import Qdx Qab Qbo Qby QcG QT ProtectedGlobal QBF QcK.
Import QtK QEr QEM QJ Q9s Qjy Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QBF QrV QbIs.
Open Scope N_scope.
  Lemma YhiY {F} g b(s t:state 64 F)o:evaluate(If g b panLang.Skip,s)=(o,t) ->YaX o -> (o=None/\t=s) \/exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\lchild(If g b panLang.Skip)s b s/\evaluate(b,s)=(o,t).
Proof.
intros E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|vs|nm fs]|]eqn:V.
2-4:injection E as<- _;contradiction Flow.
match type of E with context[negb ?c]=>destruct c eqn:Z end;cbn[negb]in E.
- left;rewrite evaluate_eqn in E;injection E as<- <-;split;reflexivity.
- right;exists w;split;[reflexivity|split;[intros ->;vm_compute in Z;discriminate Z|split;[|exact E]]].
pose proof(l_branch g b panLang.Skip s w V)as Br;rewrite Z in Br;exact Br.
Qed.
Lemma warm_safe {F}:@YEX F YTm.
Proof.
unfold YTm;apply QBF.YbOK;apply(QrV.YkU 12).
vm_compute;reflexivity.
Qed.
  End QcDs.
Module QcDt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ QT QcK QyN.
Import SourceSemantics Parameters.
Import QbJa Qmv.
Import QpI SiteTracker QVk.
Import Qbe Qas Qap QcDJ.
Import list.
Import pan_commonProps.
Import alignment.
Import Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QiN Qab QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import QVk QaT.
Import extra.
Import ffi.
Import QT QJ Qqb.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import lemmas.
Import Qab Qat Qjy.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker QeS Qke.
Import Qef.
Import Classical.
Import QbX Qqb.
Import QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows.
Import QiN QTA QjJ QCJ QRY Qwr.
Import QCB Qb1K Qb1M Qh5.
Import QlO.
Import Q0l.
Import QgI.
Import QYL.
Import QiF Qnj QgV Qkb.
Import Qa2 Qpy.
Import QMs QKr Qhl Q8O QcDi Qa7 QmZ Qha.
Import Qas5.
Import Qatg QdO QCf QaQ Qr7.
Import QsI Qlc QcDJ QbK1.
Import QAi QQt QRa QcG QbKo Qas Qgk Qby QaH QfF QS7.
Import QZJ QkY QcK Qb12 Qb3z Qbe QaM.
Import ProtectedGlobal.
Import QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX QbJa Qab Qw3 QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QeS Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc.
Import QVk SiteTracker Qdc.
Import QeS.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q0l QAw QeG Qww Qa7 Qa2.
Import QiB QHK QyN QaMx Qdx QkY QZJ Qw3 QcK Qb12 QhA.
Import Qmv Qgk QaH Qa3 QaP.
Import Qap FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Import Qr7 QdO Qas Qab QaQ Qr5 Qb3D.
Import QbX Qbe Qhl.
Import Qa9 Qat QaT QT QJ.
Import Ast HostMemory.
Import Qae2.
Import Qhl.
Import Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe Qap Qa7 QT QnC Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp.
Import Qwz QiK Qil QjF.
Import QoL.
Import QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QbY QfS Qa9 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QaM QbM QSF.
Import QbF Qbp QbAR QoL QaT Qat Qhl QR6 Qbe Qmv QT QJ Qap Qby Qab.
Import Parameters.
Import Qby Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qw3.
Import QiZ Qgk.
Import Qdx QaCs QbX Qdc QaH.
Import QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV QJ.
Import Q9K QaT.
Import QhA.
Import ProtectedGlobal QcK.
Import QgV QcG QJs Qby Qas QcDi QaM QaX Qqb Qr7.
Import QiN QbX.
Import QT Qap QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import Q8O QyN QeQ QiZ Qdc QT QaM Qab QJ Qby.
Import QbJa QeS.
Open Scope N_scope.
Lemma YhiZ f:YLN f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YLN,Yfjl in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Example no_selection_calls_in_body:allcalls(strlit "recover_authority")Yjr=[] /\allcalls(strlit "validate_authorization_checks")Yjr=[].
Proof. vm_compute;split;reflexivity. Qed.
Example fee_entries:YqE(strlit "charge_gas")=true/\YqE(strlit "charge_state_gas")=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QcDt.
Module QcDu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QQ QJ QT QcK QyN QU.
Import QpI SiteTracker.
Import Q9z Q9s QbK1 Qat.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import alignment.
Import Qat QbV Qau QfS QaT Qa9 QU QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QiN QlO QCf.
Import Q9s SiteTracker ProtectedGlobal Qmv Qa9 Qat.
Import QT QJ QQ QaT Qab QU Qau QiP QhA.
Import lemmas.
Import Parameters.
Import QaX Qau Qa9 Qat QaT.
Import QsI Qe0 SiteTracker.
Import QpI QbK1 Qmv Qau Qlc QcK QaM.
Import ProtectedGlobal QU Qab QQ.
Import QT QJ QZM QVk QbV Q9s Q9z.
Open Scope N_scope.
  Lemma Yhia {F}(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (s chosen:state 64 F)key:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun _ _=>False) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YFl,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun b len=>b=key/\len=24).
Proof.
intros M Lay Zero Run K NZ.
destruct(YflM s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
pose proof Lay as(hp&a&b&X&Ptr&A&Cap&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfWk(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
apply(YfpO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s hp Lay).
intros hp' row H' R _ b0 len Seg.
rewrite(Yne s hp' hp H' Ptr)in R.
destruct(Ydw s hp row b0 len R Seg)as(_&Le).
unfold YU;right;exact Le.
Qed.
End QcDu.
Module QcDv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qag Qj1 QJ QT QfF QbX QaX Qmv QER Qas Qby QaT.
Import panSem.
Import QaT Qat Qby Qab.
Import finite_map alist.
Import QT QJ QaH.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qag QJZ QER Qj1.
Open Scope N_scope.
  Example journal_alloc_key:YdMc(strlit "journal").
Proof. unfold YdMc;vm_compute;reflexivity. Qed.
Example opening_journal_table:List.forallb(entry_ok(strlit "journal")Yd2F)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_journal_check:keeps_key(strlit "journal")Yd2F(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDv.
Module QcDw.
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
Import Qat Qau QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QiN Qab Qau QlO QCf.
Import QKD SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QaT.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhl Qat Qau Qa9.
Import finite_map alist.
Import lemmas.
Import Qmv Qa9 Qau QcDi Q6a QKD Qat.
Open Scope N_scope.
  Lemma Yhib {F}(s:state 64 F)hp(X:word 64->N->Prop)key written second a b tab:Yeq s hp(fun b0 n=>X b0 n \/(b0=key/\n=24))[auth_row written a;auth_row second b] ->(tab=written \/tab=second) ->forall row,YaB s hp row ->Yo row=tab ->forall p k,YV row p k ->YU key 24 p k.
Proof.
intros(Rows&_)Which row R Addr p k Seg.
destruct Which as[->| ->].
- destruct(Rows(auth_row written a)(or_introl eq_refl))as(Rm&Ap).
assert(Id:row=auth_row written a)by(rewrite<-(YecU s hp row R),<-(YecU s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
- destruct(Rows(auth_row second b)(or_intror(or_introl eq_refl)))as(Rm&Ap).
assert(Id:row=auth_row second b)by(rewrite<-(YecU s hp row R),<-(YecU s hp _ Rm);now rewrite Addr).
subst row;exact(Ap key 24 p k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcDw.
Module QcDx.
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
Import Qat Qbi Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QU QQ QN QT QJ QaQ QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QaJ QN Qau Qae Qad Qbi Qbm Qa0 QlO QCf QfO QeR QMF Qlq QTp Qht.
Import QbJg Q9s QbJh QKD QQs Qaq SiteTracker QXd Qy4 QaV Qa4 Qfj QbI Qb98 QG ProtectedGlobal Qkl Qmv QJ Qa9 Qat QbLH.
Import panLang.
Import QVk QcDw QcDi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertReadX.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=Ymn written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  Theorem Yhic(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->alayout entry(fun b len=>b=key0/\len=24) ->scan entry ->alayout t(fun b len=>b=key0/\len=24) /\ scan t/\Yjf t written second/\ (forall c,(w2n c+8<=w2n written \/w2n Yy<=w2n c) ->memory t c=memory entry c) /\ (forall h old fresh warm,Yn entry h ->List.Forall2(YaU entry bs)(block_rows++[YaL])old ->List.Forall2(YaU entry tx)tx_rows fresh ->List.Forall2(YaU entry msg)message_access_rows warm ->Ydn entry h owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory entry a).
Proof.
intros M0 Base Global W S Dist Lex Here En E Flow Init InitCap Key0 Layout(Scan&Sep).
unfold alayout in Layout.
pose proof(path_mapped _ _ _ _ M0 Global)as M.
destruct(Yfjz head u q args body ls rt written second M W S Lex Here En)as(-> &tab&key&Which&K&T&Arg&V).
assert(Ek:key=key0)by(unfold Ya in K,Key0;rewrite Key0 in K;injection K as E0;exact(eq_sym E0));subst key0.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mu.
destruct(YcOd entry t o(proj1 Mu)E Flow)as[ret ->].
destruct Layout as(hp&a&b&X&H&Al&Cap&Pair&Bounds&Prefix&Cover&Directory&Index).
destruct(YflO start head u q args key M0 Base Global Lex Here K)as(pre&locals0&z&Visit&_&_&_&KeyHeap&Low&_&_&_&Query&ceiling&Ceil&High&Lim).
pose proof(YflP head pre initial key M Init InitCap Visit KeyHeap)as InitialFloor.
change(sourceBase<=w2n key)in Low;change(2701131776<=w2n key)in Low.
unfold Yn in H;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ceil;injection Ceil as<-.
pose proof(Yhib entry hp X key written second a b tab Pair Which)as Away.
destruct(Yfjx entry t hp X(fun b len=>b=key/\len=24)written second a b tab key ret Pair ltac:(intros p0 k0[O|(-> & ->)];[exact(Bounds p0 k0 O)|split;[lia|split;[lia|exact High]]])Dist Which ltac:(lia)High Away Query H Al Cap Mu T Arg V E)as(top&a0&b0&Top&AlTop&Span&Next&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(NextScan:YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ YbA t msg/\ Yj7 t bs tx msg owns X/\ YfpC t top X).
{ refine(YfpD entry t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top owns X Mu Directory Sep H Top AlTop Span Cover Index _ Dom Byte _).
+intros name I;exact(YbU name _(YbM name 8)_(proj1(forallb_forall _ _)setter_scan_names_checked name I)entry t _(proj1 Mu)E).
+intros base len c O C;exact(Kept base len c O C). }
split.
- exists top,a0,b0,X.
split;[exact Top|split;[exact AlTop|split;[exact(proj2 Span)|split;[exact Next|]]]].
split;[intros base len O;destruct(Bounds base len O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj(proj1(proj2(proj2 NextScan)))(conj(proj1 NextScan)(proj2(proj2(proj2 NextScan)))))).
- split.
+split;[eapply YdV;exact(proj1 NextScan)|exact(proj1(proj2 NextScan))].
+split;[|split].
*exists top,a0,b0;split;[exact Top|split;[exact AlTop|split;[lia|]]];split;[|exact(proj2 Next)].
intros row I;destruct(proj1 Next row I)as(Ready&Apart);split;[exact Ready|].
intros base len c k(-> & ->)Seg;exact(Apart _ _ _ _(or_introl Prefix)Seg).
*intros c[Before|Up].
-- destruct(N.le_gt_cases 88(w2n c))as[L|L].
++apply(Kept _ _ c Prefix);unfold YD;change(w2n YnM)with 88;lia.
++assert(Bad:~memaddrs entry c)by(change(~memaddrs u c);rewrite(proj2 Mu);intros Inside;pose proof(proj1(YDy c Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Yf1g entry t _ _ c(proj1 Mu)Bad(YaxL _ _ _ _ setter_decl)E).
-- destruct Which as[->| ->];[apply(YfpJ entry t hp written a key ret(proj1(proj1 Pair _(or_introl eq_refl))))|apply(YfpJ entry t hp second b key ret(proj1(proj1 Pair _(or_intror(or_introl eq_refl)))))];assumption.
*intros h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0.
destruct(Cover h old0 fresh0 warm0 Hh Bl0 Tl0 Wl0 G0 a0' At0)as(b1&len1&Xb&Cb).
exact(Kept b1 len1 a0' Xb Cb).
Qed.
End InsertReadX.
End QcDx.
Module Q9N.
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
Import alignment.
Import Qat QbV Qa0 Qau QfS Qae QaT Qa9 QU QY QQ QT QJ QZ QaQ QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import QZ QT QU Qaa QiN QQ Qac Qab Qau Qae Qad QbE Qa0 QlO QCf QfO Qht.
Import Qaq SiteTracker QXd Qy4 QaV QG ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import Qa0 QbE Qat QbV Qby QcDx QT QJ QG QQ QaT Qae Qad Qab QU Qau Qaa QZ QiP QhA.
Import lemmas.
Import Qy4.
Import Parameters.
Import Qc7 Qa0 Qau Qa9 Qat QaT QbE QZ Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac QG Qhl Qat Qau Qa9 QcG Qad QGI Q2G Qaa QaT.
Import extra.
Import ffi.
Import QY Qqb Qmv QaV Q8O QT Qad QQ QJ Qjy QZ QU Qac QhI QbY Qab Qat QfS QbV Qa0 Qa9 QbE Qae Qaa Qau Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import QaV Qaq Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qa0 QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import SiteTracker.
Import QEH.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1N Qb1M Qb1Z Qdc Qh5 Qawt.
Import Qb4T Qawp Qb52 Qb53.
Import Qb54 QlO.
Import QfO QdO Qa0.
Import Q0l.
Import QkY QfA Qht Qbe QgI.
Import QYL.
Import QSw QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP QaQ QbE Qc7 Qkt.
Import QkM.
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QaZ Qac Qaa QG.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qaq Qad Qhl QaT Qat Qau QhA Qae Q8O QJ QaV QY QcDi QsA Qy4 QZM Qca QcDx Qa9 QbV Q6a.
Open Scope N_scope.
  Lemma ready_frame {F}(s t:state 64 F)hp stop r:YaB s hp r ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YV r b n ->YD b n cell ->memory t cell=memory s cell) ->YaB t stop r.
Proof.
intros(Base&Width&Wide&C)Le Dm Bm Keep.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ygu s t hp stop _ _ _(table_lanes r)_ C Le Width eq_refl Dm Bm Keep).
Qed.
  Definition Ydl {F}(u:state 64 F)(tx:word 64):=exists hp,Yn u hp/\ forall off,(off=16 \/off=48) ->exists row,Yl u tx off=Word(Yo row) /\YaB u hp row.
Lemma Yhid off:(off=16 \/off=48) ->exists spec,List.In spec tx_rows/\record_offset spec=off.
Proof.
intros[->| ->].
- exists Yxp;split;[unfold Yxp,tx_rows;cbn[List.In];tauto|reflexivity].
- exists(Build_record_table 48 32 32 8);split;[unfold tx_rows;cbn[List.In];tauto|reflexivity].
Qed.
  Theorem Yhie {F}(head u t:state 64 F)ls(written second:word 64) (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)(owns:word 64->N->Prop) (start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->Ymn written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns(set_locals ls(dec_clock u))(fun b len=>b=key0/\len=24) -> (registered_scan_tables(set_locals ls(dec_clock u))bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA(set_locals ls(dec_clock u))msg) ->Ydl(set_locals ls(dec_clock u))tx ->Ydl t tx.
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc(hq&Hq&Rd).
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay Sc)as(_& (Sct&_) &_&Kept&Read).
set(entry:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof(proj1(proj1 Sc))as(h1&os&fs&ws&Ptr&Al1&Cap1&BsTx1&TxF1&_&_&_&_&_&Bl&Tl&Wl&G&_&_).
pose proof(Yne _ hq h1 Hq Ptr)as Eq1;subst hq.
destruct(YqA _ t h1 ret Me Ptr Al1 Cap1 E)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Yhid off Hoff)as(spec&Tin&Eoff).
destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Ybv entry tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
rewrite Eoff in SlotI.
assert(Ai:Yo row=Yo item)by(rewrite Slot in SlotI;injection SlotI as E0;exact E0).
assert(It:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq;apply in_elt).
pose proof(proj1(proj1 G item It))as Ri.
pose proof(YecV entry h1 h1 row item Ready Ri Ai)as Er;subst row.
exists item;split.
- unfold Yl in*;rewrite(Read h1 os fs ws Ptr Bl Tl Wl G);[exact Slot|].
right;left;unfold YD;destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(Ycm2 t h1 top item);[|lia].
apply(ready_frame entry t h1 h1 item Ready(N.le_refl _)Dm Bm).
intros b0 n0 cR Seg C;apply(Read h1 os fs ws Ptr Bl Tl Wl G).
right;right;right;exists item,b0,n0;exact(conj It(conj Seg C)).
Qed.
End Q9N.
Module QcDy.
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
Import alignment.
Import Qat QbV Qau QfS Qae QaT Qa9 QT QJ QZ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa QiN Qab Qau Qae QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import Qat QbV Qby QcDx QT QJ QaT Qae Qab Qau Qaa QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qau Qa9 Qat QaT QZ Qaa.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qhl Qat Qau Qa9 QcG Qaa QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QJ Qjy QZ QhI QbY Qab Qat QfS QbV Qa9 Qae Qaa Qau Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP QaQ.
Import QT QZ Qap Qa2 Qpy Qa7 QaZ Qaa.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qhl QaT Qat Qau QhA Qae Q8O QJ QcDi QcDx Qa9 Q9N QbV.
Open Scope N_scope.
  Lemma YHz {F}(s t:state 64 F)tx hp top:Ydl s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->w2n tx+72<=w2n hp ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydl t tx.
Proof.
intros(hq&Hq&Rd)H Ht Le Dm Bm TxH Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq;injection Eq as<-.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot|].
destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt hq);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b n cR Seg C;destruct(Ydw s hq row b n Ready Seg)as(_&Hi).
apply Keep;unfold YD in C;lia.
Qed.
End QcDy.
Module QcDz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH QZ QJ QT QfF QbX Qae QaX QJS Qmv Qas Qby QaT.
Import panSem.
Import Qa0 QaT QbE Qat QbV Qby Qae QZ Qab.
Import finite_map alist.
Import QT QJ QaH.
Import asm.
Import QiB QaM QaX QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import QJZ QZ Q9N QbV.
Open Scope N_scope.
    Lemma Yhif {F}(s:state 64 F)bs tx fence hp:Yej7 s bs tx fence ->Yn s hp ->w2n fence<=w2n hp ->Ydl s tx.
Proof.
intros(old&fresh&Bl&Tl&Rd)H Le.
exists hp;split;[exact H|].
intros off Hoff.
destruct(Yhid off Hoff)as(spec&Tin&Eoff).
destruct(Ybv s tx tx_rows fresh spec Tl Tin)as(pre&item&post&Eq& ((_&Slot) &_)).
rewrite Eoff in Slot.
exists item;split;[change(Yl s tx off=Word(Yo item))in Slot;exact Slot|].
apply(Ycm2 s fence hp item);[|exact Le].
apply Rd;apply in_or_app;right;rewrite Eq;apply in_elt.
Qed.
End QcDz.
Module QcE0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qbi QaD QaJ Qae Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QbV QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby QaD Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QbLL QeR Qas QbV Qa0 Qbi QaT Qbm Qb5.
Import Qht QdO Qat Qa9 Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaJ QaD QlO.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD Qbm Qbi QaJ QeR QZM QT QJ QQ Qae Qad Qab QiP QhA QaX Qa0 Qau Qa9 QaT Qat QbNK QVk QdY QbV.
Open Scope N_scope.
  Theorem Yhig {F}{extra:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->YbA s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t extra/\ YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(Yne s h hp H0 H)as E;subst h.
destruct(Yfuw s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YyO s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydw s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yo r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YD in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcE0.
Module QcE1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qat Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS QdY Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import Qby Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv QbLL Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QT QiN Qab.
Import QlO QCf.
Import QdO QaT QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l QdY Qat.
Open Scope N_scope.
  Lemma Yhih {F}{E:word 64->N->Prop}(s t z:state 64 F)(hp stop:word 64)(X:word 64->N->Prop)pair moved(lo written:word 64):Yeq s hp(fun b len=>X b len \/E b len)pair ->Yeq t stop(Yur lo written)pair -> (forall row,List.In row pair ->Yau(YV row)moved) ->memory z=memory t ->memaddrs z=memaddrs t ->be z=be t ->Yeq z stop(fun b len=>(X b len \/YV moved b len) \/E b len)pair.
Proof.
intros Pre Post PA Mz Dz Bz.
pose proof(YyO t z stop stop _ pair Post(N.le_refl _)Dz Bz(fun r b n a _ _ _=>f_equal(fun m=>m a)Mz))as G.
split;[|exact(proj2 G)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b n c k[[Xb|Mb]|Eb]Sg.
- exact(proj2(proj1 Pre r I)b n c k(or_introl Xb)Sg).
- exact(YCx r moved(PA r I)b n c k Mb Sg).
- exact(proj2(proj1 Pre r I)b n c k(or_intror Eb)Sg).
Qed.
End QcE1.
Module QcE2.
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
Import alignment.
Import QcC QcF Qat QbV Qau QfS Qae QaT Qa9 QT QJ QZ QaQ QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa QiN Qab Qau Qae QbE QaR QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import QbE Qat QbV Qby QcDx QT QJ QaT Qae Qab Qau Qaa QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qau Qa9 Qat QaT QbE QZ Qaa.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qhl Qat Qau Qa9 QcG Qaa QcF QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QJ Qjy QZ QhI QbY Qab Qat QfS QbV Qa9 QbE Qae Qaa Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qap Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi QcDx QaR Qab QT QJ Qr5 Qef Qas QhA Qau Qat QcF Qae QZ Qa9 Qaa QaT QbE QaQ QcC Q9N QbV.
Open Scope N_scope.
  Theorem Yhii {F}(s t:state 64 F)bs tx msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ydl s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydl t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own(hq&Hq&Rd)H Ht Le TxEnd Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhid off Hoff)as(spec&Member&Eoff).
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Yba s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yo q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot| |];destruct Hoff as[-> | ->];rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydw s hq row b len Ready Seg)as(L&Hi).
unfold YU in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
unfold YD in C.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in*;lia.
Qed.
End QcE2.
Module QcE3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qae QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qjy.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qae Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 Qae QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QT QiN Qab.
Import QlO QCf.
Import QdO QaT Qae QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l.
Import Qat QVk.
Open Scope N_scope.
  Lemma Yhij {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
End QcE3.
Module QcE4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv Qae QZ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qjy QZ.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QZ QhI QbY Qab Qat QfS Qa9 Qbi QaD Qae Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab Qbi.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QaD QZ Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas Qbi QaT.
Import QdO Qat Qa9 Qae QJ QZ Qab QT QaQ.
Import QaD QlO.
Import pan_commonProps.
Import Qas QfS QT QiN Qab.
Import QlO QCf.
Import QdO QaT Qbi Qae QaQ QZ.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l.
Import Qat QaD QVk.
Open Scope N_scope.
  Lemma Yhik {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma Yhil {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma Yhim {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->exists w1,List.In w1 wl/\Yl s msg 152=Word(Yo w1).
Proof.
intros W;unfold QaD.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
Qed.
End QcE4.
Module QcE5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qae QQs QZ QQ QJ QcU Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 QbE QcU Qae Qaa Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau Qa0 QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qdr Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae Qwr.
Import Qau Qby QbE QZ Qaa QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qdr QbLK Qas Qaa Qa0 QbE QaT.
Import Qht QdO Qat Qa9 Qau Qae QJ QZ Qab QQ QT QU QaQ.
Import QcU QlO QbLT QcF.
Import pan_commonProps.
Import Qas QfS QT QiN QQ Qab.
Import QlO QCf.
Import QdO QaT Qa0 QbE Qae QaQ Qau QZ QU Qaa Qht.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l QcF.
Import Qat QbLe QbLK QbLT QVk QcU QbLj QbNI QcE4 QxM QazI Qdr.
Open Scope N_scope.
  Theorem Yhin {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaT s hp r/\w2n key+24<=w2n hp) ->Yaw r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->storage_before s tx fence ->storage_before t tx fence.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(Yhik s h1 hp Ptr H)as E1;subst h1.
pose proof(Yhik s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yfuq s bs tx msg fence first _ child RTo(ex_intro _(Yo r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(Yhik s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yo row=Yo r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Yba s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfpr s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfpP s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfpe s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhil t z stop Gzt Hs)as Hz.
pose proof(Yh6 t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhim s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yo w1=Yo r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(tab&TsN& (DomS&Field) &Root&Below&End).
assert(InPeer:List.In(Build_record_table 32 20 24 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fs _ Tl InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
change(Yl s tx 32=Word(Yo q))in Sl;rewrite Field in Sl;injection Sl as ->.
pose proof(QazI.YeXB(os++fs)wl q r ND IqCold Iw)as Ne.
pose proof(proj2 G r q Iw' IqFull(not_eq_sym Ne))as Apq.
exists(Yo q);split;[rewrite(Gk _(or_intror(or_introl eq_refl)));exact TsN|].
split;[split;[rewrite Dts;exact DomS|]|split;[|exact(conj Below End)]].
- unfold Yl in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Field|].
unfold YD;rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- unfold YeB,Yl in*.
rewrite(Keep(Yo q)88(Yo q+n2w 56)%w);[exact Root|lia|lia|lia| |].
+intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
+unfold YD;rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End QcE5.
Module QcE6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qae QQs QZ QQ QJ QcU Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa9 QbE QcU Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qau Qby Qbh QbE QZ Qaa QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv QbLK Qas Qaa QbE QaT.
Import Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qab QQ QT QU QaQ.
Import QcC QcU QlO QbLT QcF.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import QdO.
Import QQs SiteTracker.
Import Q0l.
Import QbLe QbLK QbLT QbNI QcE4 QazI.
Import Qby.
Import QaX.
Import QcG.
Import Qqb.
Import QkY Qht Qbe QgI.
Import QYL.
Import QbLj QcC QcF QKD QVk Qmv QiF Qef Qnj Qha QgV Qkb QiP QaQ QbE.
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QaZ Qaa.
Import Qbh ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qhl QaT Qat Qau QhA Qae Q8O QJ QcDi QcDx Qa9 Q9N.
Open Scope N_scope.
  Theorem Yhio {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaT s hp r/\w2n key+24<=w2n hp) ->Yaw r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ydl s tx ->Ydl t tx.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&ND&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(Yhik s h1 hp Ptr H)as E1;subst h1.
pose proof(Yhik s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yfuq s bs tx msg fence first _ child RTo(ex_intro _(Yo r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(Yhik s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yo row=Yo r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Yba s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfpr s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfpP s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfpe s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhil t z stop Gzt Hs)as Hz.
pose proof(Yh6 t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhim s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yo w1=Yo r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
intros(hq&Hq&Rd).
pose proof(Yhik s hq hp Hq H)as Eq0;subst hq.
exists stop;split;[exact Hs|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot0&RdyR).
destruct(Yhid off Hoff)as(spec&Member&Eoff).
destruct(Ybv s tx _ fs _ Tl Member)as(xs&q&ys&EqF& (_&Sl) &_).
rewrite Eoff in Sl.
assert(IqCold:List.In q(os++fs))by(apply in_or_app;right;rewrite EqF;apply in_elt).
assert(IqFull:List.In q((os++fs)++wl))by(apply in_or_app;left;exact IqCold).
assert(Same:q=row).
{ apply(Yba s hp hp q row(proj1(proj1 G q IqFull))(YaQ s hp row RdyR)).
change(Yl s tx off=Word(Yo q))in Sl;congruence. }
subst q.
pose proof(QazI.YeXB(os++fs)wl row r ND IqCold Iw)as Ne.
pose proof(proj2 G r row Iw' IqFull(not_eq_sym Ne))as Apq.
destruct(proj1(proj1 G row IqFull))as(Bq&Wq&Wide&Rep).
exists row;split.
- unfold Yl in*;rewrite<-Mzt,(Fz tx 72 _ To);[exact Slot0|].
unfold YD;destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hp stop row RdyR Bl1 Dts Bts).
intros b len cR Seg C.
destruct(YcE s hp _ _ _ _ Rep Bq Wide b len Seg)as(L88&L24&Lhp).
apply(Keep b len cR L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sg;exact(Apq _ _ c k Seg Sg).
Qed.
End QcE6.
Module QcE7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qae QQs QZ QQ QJ QcU Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qau Qjy QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa9 QcU Qbi QaD Qae Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ Qbi.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qau Qby Qbh QaD QZ QcU Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QbLK Qas Qbi QaT Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qab QQ QT QU QaQ.
Import QaD QcC QcU Qlq QlO QbLT QcF QtS.
Import pan_commonProps.
Import Qas QfS Qb5 QT QiN QQ Qab.
Import QlO QCf.
Import QfO QdO QaT Qbi Qae QaQ Qau QZ QU Qht.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l QcF Qbh QSw.
Import Qat QbLe QbLK QbLT QaD QVk QcU Qlq QtS QcC QbLj QbNI QbLf QcE1.
Open Scope N_scope.
  Lemma YwQ {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
Lemma Yhip {F}(s t:state 64 F)(h:word 64):globals t=globals s ->Yn s h ->Yn t h.
Proof. unfold Yn;intros G A;rewrite G;exact A. Qed.
Lemma Yhiq {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->exists w1,List.In w1 wl/\Yl s msg 152=Word(Yo w1).
Proof.
intros W;unfold QaD.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|exact(proj2(proj1 R1))].
Qed.
Theorem Yhir {F}{Ex:word 64->N->Prop}(s t:state 64 F)(child:word 64)r(key:word 64)ret(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaT s hp r/\w2n key+24<=w2n hp) ->Yaw r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Yjf t written second/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ w2n fence<=w2n msg/\w2n msg+176<=w2n first.
Proof.
intros M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
destruct(TrK hp H)as(Tr&Ka).
pose proof RC as((h1&os&fs&wl&Ptr&_&_&L1&L2&L3&L4&L5&_&_&Bl&Tl&Wl&G&_&_) & (h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&_&Ready&_)).
pose proof(YwQ s h1 hp Ptr H)as E1;subst h1.
pose proof(YwQ s h0 hp H0 H)as E0;subst h0.
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as RTo.
destruct(Yfuq s bs tx msg fence first _ child RTo(ex_intro _(Yo r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YwQ s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yo row=Yo r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Yba s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
destruct(Yfpr s t X child r hp key ret bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run S152 RC Ix Cov IxCov Bo To Fo)as(z&Mz&MG&Dtz&Btz& (RCz&Ixz) &Fz&_).
destruct(YfpP s t child r hp key written second a0 b0 ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap GroupB PA0 Run)as(stop&moved&Hs&Als& (Bl1&Bl2) &Am&_&_&Trm&Gt&PAm&_&Keep&Dts&Bts).
destruct(Yfpe s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(_&Gk).
assert(Mzt:memory z=memory t)by exact(eq_sym(f_equal fst MG)).
assert(Gzt:globals z=globals t)by exact(eq_sym(f_equal snd MG)).
pose proof(Yhip t z stop Gzt Hs)as Hz.
pose proof(Yh6 t z stop moved Mzt(eq_sym Dtz)(eq_sym Btz)Trm)as Trz.
destruct(Yhiq s msg wl Wl)as(w1&Iw&Ew1).
assert(Aw:Yo w1=Yo r).
{ rewrite S152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea). }
assert(Iw':List.In w1((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr)Aw)as Ew;subst w1.
assert(Lz:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z Ex).
{ exists stop,a0,b0,(fun b len=>X b len \/YV moved b len).
split;[exact Hz|split;[exact Als|split;[exact Bl2|split]]].
{ exact(Yhih s t z hp stop X[auth_row written a0;auth_row second b0]moved YnM written Group Gt PAm Mzt(eq_sym Dtz)(eq_sym Btz)). }
split;[|split;[left;exact Pre|split;[|split]]].
- intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct(proj1 Trz)as(Bm&Wm&Sm&Rpm);exact(YcE z stop _ _ _ _ Rpm Bm Sm base len Mb).
- exact(Yfpt s z bs tx msg fence first owns X hp os fs wl r moved stop H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fz Iw' Hz(proj1 Trz)Am(fun base bytes cell P1 P2 P3 P4 P5=>eq_trans(f_equal(fun m=>m cell)Mzt)(Keep base bytes cell P1 P2 P3 P4 P5))).
- exact(Yfps z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCz(fun b len P=>or_introl P)).
- assert(Gz:FLOOKUP(globals z)(Yag false)=FLOOKUP(globals s)(Yag false)).
{ rewrite Gzt;exact(Gk _(or_intror(or_intror(or_introl eq_refl)))). }
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)r).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yo index)88(or_introl(conj eq_refl eq_refl)))wl r c k Wl Iw(proj1 Tr)Sg). }
assert(Hd:YRc s z(Yo index)).
{ intros c C;rewrite Mzt;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx C). }
exact(Yfpu s z hp stop index moved X H Name Ready IxCov Gz Hd Hz). }
split.
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z t stop stop _ Lz Ixz Mz Hz Hs Als(conj(N.le_refl _)Bl2)_ Dtz Btz _).
+intros k _;rewrite<-Gzt;reflexivity.
+intros c _;exact(f_equal(fun m=>m c)(eq_sym Mzt)).
- split;[exact(Yz2 z t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Mz(eq_sym Mzt)(eq_sym Gzt)Dtz Btz Fo(conj(YdV z bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCz)Ixz))|].
split;[exists stop,a0,b0;exact(conj Hs(conj Als(conj Bl2 Gt)))|].
split;[intros b1 len c O C;rewrite<-Mzt;exact(Fz b1 len c O C)|exact(conj L3 L4)].
Qed.
End QcE7.
Module QcE8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qae Qaa Qad QaM Qab Qaj QJ QQ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QRj QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import Qaj QhI QbY Qab Qat QfS.
Import Qby Qaa Qb2 Qa9 Qap Qbv.
Import panSem.
Import QKD Qat Qa9 Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy Qbv Qae Qaa Qap Qb2.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qb2 Qbv Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker.
Import Qab QaR QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qat Qa9 Qae QJ Qad Qab QQ QT QaQ.
Import QaR Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import QRj Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QWs QiP QhA.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z QKD Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Qdx QpI Qaj QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l Qat QaT Qa9 QbNL Qb2 Qbv Qlq QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx QRj QQ Qdx QaR QkY QfO Qht Qad Qae Qaa QZJ QcK Qb12 QhA QJ QaQ Qaj QT Qab.
Import ProtectedGlobal.
Import Qap QbNR QcE0 QxM Q9N QcDy QcE7.
Open Scope N_scope.
  Theorem Yhis {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n a<w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a _ Hi;apply Keep;lia).
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YBr _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(Y0k _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx s t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(YHz s t tx hp top RdS H Ht Sp1 Dm Bm);[lia|intros a Ha;apply Keep;lia]]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YwQ _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
Theorem Yhit {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord Eq Dm Bm watch J(Js&KRw).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
apply(Yhis head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Me Pre Ord);[|intros key _;now rewrite Gl|exact Dm|exact Bm|intros j _;now rewrite Mem|exact KRw|exact Js].
intros hp H;pose proof Js as((_&_&Tb&_) &_);pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YwQ _ hq hp Hq H)as E;subst hq.
exists hp;split;[unfold Yn;now rewrite Gl|split;[exact Al|split;[lia|split;[exact Cap|intros a _;now rewrite Mem]]]].
Qed.
End QcE8.
Module QcE9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY Qas Qau Qgk Qby Qae Qaa Qad QaM QY Qab QJ QG QQ QN QT Qac QaH QfF Qah ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv Qbo QKD QHK QbI QVk.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Import Parameters.
Import Qa6 QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QhI Qan QeI QbY Qab Qat QfS QbV.
Import Qby Qaa Qb2 Qa9 QcH Qaq Qau Qap Qbv.
Import panSem.
Import QKD Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qat Qjy Qbv Qae Qaa Qau Qap Qb2.
Import asm.
Import Qk2 Qlc QaS.
Import list.
Import alist.
Import Base.
Import QT QN QbI QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import QaV Qaq Qac.
Import Qbo Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qan Qah Qa6 Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv Qaw QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QeI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef QbI.
Import Classical.
Import QJ Qaq Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qb2 Qbv Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR Qa6 QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qau Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QbV Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau Qae QJ Qad QY Qab QQ QG QN QT QaQ.
Import QaR QcH Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import QbJf Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK Qb12 Qb3z QaM QbFK.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA QcH.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z Qaw QKD Qmv QbV Qat Qau Qa9 QbJX Qab QHK QbJe QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae Qaa Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QaS Q9z QG Qan Qah Qdx QpI QaV Qbo QbKU QbKB QEM QbI.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O QaS Qa6 QVk QKD QyN Qaw Qdc Qas QjN QdH QoT Qa7 QmZ.
Import QkO Q7E Qap.
Import QsI Qe0 SiteTracker.
Import QpI QcK Q0l QaR QaT QeI QbNR QbNP QbKU QbJe QXv Qca Qb2 Qbv Qlq Qat QbV Qa9 QbNL QN QT QJ QQ Qac QY Qab Qbo QaV Qb12 QaQ Qaq Qad Qae Qmv Qb1Z Qaa QaM Qah Qf0 QG Qlc QcH Qau QbjS QbFK Q9z QbJf QcE0 QxM Q9N QcE2 QcE7.
Open Scope N_scope.
  Theorem Yhiu {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64)(rv:panSem.v 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ylz(set_locals ls(dec_clock x)) ->reached Yev st Ylz(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->o=Some(panSem.Return rv) ->rv<>ValWord(n2w 0) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first owns ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->exists key,Yn(set_locals ls(dec_clock x))key/\rv=ValWord key/\ J t/\Y7 t bs tx msg fence first(Yk7 owns key) /\(forall a,YcI key 20 a ->YD key 24 a).
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Ret Nz RTo Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydw _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yo(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfjr _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Al8:YaJ(w2n a+8)(globals(set_locals ls(dec_clock x))))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoW:w2n wsF+640<=w2n a)by lia.
assert(Fl:YaX o)by(destruct o;[exact Fin|exact I]).
exact(Yfv3 start _ a wsF M(Yaa _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yh0 Ylz _ _(proj1 Me)(Yfmq input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
subst o.
destruct(YfWk _ t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YwQ _ top(Yac hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfWf start _ t rv M(Yaa _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
exists hp;split;[exact H|split;[exact Erv|]].
assert(KR:Y7 t bs tx msg fence first(Yk7 owns hp))by exact(YgqE _ t bs tx msg fence first hp _ owns RTo Pre H Hz At B1 B2(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
refine(conj _(conj KR Words)).
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhii _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YwQ _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcE9.
Module QcEA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ QcU QaV Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ QcU Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa9 QcU QaJ Qae Qaa Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qau QaJ Qby QZ Qaa QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QaJ QcU QlO QbLT QcF.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QfO QdO QaT Qae QaQ Qau Qad Qht.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ Qa9.
Import Q0l QcF.
Import Qat QaJ QVk QcU.
Import QT QU QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 QbNM QbLT Q7E Qap Qaa QbLj QbNI QaV.
Import Parameters.
Import QxM QcE5 Q9N QcE6 QcE7.
Open Scope N_scope.
  Theorem Yhiv {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)r(key:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")key -> (forall hp,Yn s hp ->YaT s hp r/\w2n key+24<=w2n hp) ->Yaw r<=24 ->aligned 3 key ->Yau(fun b len=>b=key/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yl s msg 152=Word(Yo r) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t.
Proof.
intros M Fr Ev Slot Ha TrK Bytes Aa Ap Run Fin S152 Bo To Fo watch J((Lay& (_&Ix) &_&Wt) &PL&StS&RdS).
destruct(Yfuy s t o(proj1 M)Run Fin)as(ret& ->).
pose proof Lay as Lay0;pose proof Lay as Lay1.
destruct(Yhir s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo)as(Lt&Sct&Tbt&OwnF&Lm1&Lm2).
destruct Lay0 as(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
destruct(TrK hp H)as(Tr&Ka).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
assert(PA0:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r).
{ pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay1 hp a0 b0 H GroupB)as RTo.
destruct(Yfuq s bs tx msg fence first _ child RTo(ex_intro _(Yo r)(conj Ev(conj Slot S152))))as(h2&row&Hh2&_&_&Srow&Rrow&ApRow).
pose proof(YwQ s h2 hp Hh2 H)as E2;subst h2.
assert(Ar:Yo row=Yo r)by(rewrite Slot in Srow;injection Srow as Ea;exact(eq_sym Ea)).
pose proof(Yba s hp hp row r Rrow(proj1 Tr)Ar)as Er;subst row.
intros row I b1 n1 c k Sg Sr;exact(ApRow b1 n1 c k(or_intror(ex_intro _ row(conj I Sg)))Sr). }
assert(KF:forall hp' r',Yn s hp' ->Yl s msg 152=Word(Yo r') ->Ybl s hp' r' ->w2n key+24<=w2n hp' /\Yau(fun c k=>c=key/\k=24)r' /\Yeq s hp'(Yur YnM written)[auth_row written a0;auth_row second b0] /\ (forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)r')).
{ intros hp' r' H' S' R'.
pose proof(YwQ s hp' hp H' H)as E3;subst hp'.
assert(Ar:Yo r'=Yo r)by(rewrite S152 in S';injection S' as Ea;exact(eq_sym Ea)).
pose proof(Yba s hp hp r' r R'(proj1 Tr)Ar)as Er;subst r'.
exact(conj Ka(conj Ap(conj GroupB PA0))). }
destruct(Yfpf s t bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child key written second a0 b0 ret M Fr Ev PL(ex_intro _ _ Slot)Ha Aa KF Run)as(_&_&_&_&_&_&_&_&_&_&_&PLt).
destruct(Yfpe s t child r hp key ret M Ev Slot Ha Tr H Al Cap Bytes Aa Ka Ap Run)as(Hi&_).
split;[|exact(conj PLt(conj(Yhin s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo StS)(Yhio s t child r key ret written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns M Ev Slot Ha TrK Bytes Aa Ap Run S152 Lay Ix Bo To Fo RdS)))].
split;[exact Lt|split;[exact Sct|split;[exact Tbt|]]].
intros a W;rewrite<-(Wt a W).
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(HL:w2n Yy=2952790016)by(vm_compute;reflexivity).
pose proof(w2n_lt first)as FL.
unfold YH,scratchStart,scratchEnd in Fr;destruct Fr as(F1&F2&_).
destruct W as[->|[->|[->|[->| ->]]]].
1-3:apply Hi;rewrite HL,Yq by lia;lia.
1-2:apply(OwnF fence(w2n first-w2n fence)_ Fo);unfold YD;rewrite Yq by lia;lia.
Qed.
End QcEA.
Module QcEB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD Qat Qa9 Qmv QU QaB Qae QZ QQ QJ QcU QaV Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcU Qat Qr8 QaB Qjy QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QhI QaB QbY Qab Qat QfS Qa9 QcU Qae Qap QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ QaB.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QZ QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E QRD Qas QaT.
Import QfO Qht QdO Qat Qa9 Qae QJ QZ Qab QQ QT QU QaQ.
Import QcU QlO.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QfO QdO QaT Qae QaQ Qht.
Import QKD SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import Qat QVk QcU.
Import QT QU QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E QaV Qa9 Qap QbNN QbNM QxM Q9N QcEA.
Open Scope N_scope.
  Lemma Yhiw {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
Theorem Yhix {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yl s msg 152=Word(Yo r) ->(forall hp,Yn s hp ->YaT s hp r) ->aligned 3 key/\Yau(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t.
Proof.
intros M Fr Ev KeyP Run0 Fin Bo To Fo watch J J0.
destruct(Yfuy s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(Yfv1 s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run(proj1(proj2 J0)))as(r&S152&Slot&Bytes&TrR).
destruct(Yhiw s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
exact(Yhiv head s t child r key o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Fr Ev Slot Ha(fun hp H=>conj(TrR hp H)(Ka hp H))Bytes Aa Ap Run0 Fin S152 Bo To Fo J0).
Qed.
End QcEB.
Module QcEC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD Qat Qa9 Qmv QU Qad Qae QZ QQ QJ QcU QaV Q8O QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcU Qat Qr8 Qjy QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU QhI QbY Qab Qat QfS Qa9 QcU Qae Qap QcF QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QZ QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E QRD Qas QaT.
Import QfO Qht QdO Qat Qa9 Qae QJ QZ Qad Qab QQ QG QN QT QU QaQ.
Import QcU QlO QcF.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QfO QdO QaT Qae QaQ Qad Qht.
Import Q9s QKD SiteTracker QG ProtectedGlobal Qmv QJ.
Import Q0l QcF QSw.
Import Qat QVk QcU.
Import QT QN QU QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E QaV Qa9 Qap QbNN.
Import QsI Qe0 SiteTracker.
Import QpI Qmv QcK Qr8 QaM.
Import ProtectedGlobal QG Qad QU Qab QQ.
Import QN QT Qae QJ QbNN Q9z QRD Q0l QSw Qca Q9s QxM Q9N QcEB QcE7.
Open Scope N_scope.
  Lemma Yhiy {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yv3 s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yl s msg 152=Word(Yo r) /\forall hp,Yn s hp ->YaT s hp r.
Proof.
intros(RM&_&W152&_).
destruct W152 as(h1&r&G152&Tr1).
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(Yfuz s msg warm Wl)as(w1&Iw&Ew1&_).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yo w1=Yo r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Yba s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|].
intros hp H;pose proof(YwQ s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
Theorem Yhiz {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaT s hp r0 ->Yl s msg 152=Word(Yo r0) ->YRc s z(Yo r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->J t'.
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Ylz)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfWk(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(YdG _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhiy s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yac hp(n2w 24)))by exact Hz.
refine(Yhix head _ t' child o' written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Fr Evu _ Run Fin Bo To Fo Jw).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yl(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yl s msg 152).
{ unfold Yl;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yo r=Yo r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YRc s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yo r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YIe s _ hp(Yac hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(Yecu s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YwQ _ hp'(Yac hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcEC.
Module QcED.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD Qat Qa9 Qmv QU Qad Qae QZ QQ QJ QcU QaV Q8O QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcU Qat Qr8 Qjy QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG QZ QU QhI QbY Qab Qat QfS Qa9 QcU Qae Qap QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import QaV.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qby QZ QcU Qap.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E QRD Qas QaT.
Import QfO Qht QdO Qat Qa9 Qae QJ QZ Qad Qab QQ QG QN QT QU QaQ.
Import QaR QcU QlO.
Import pan_commonProps.
Import Qas QfS QiN Qab.
Import QlO QCf.
Import QfO QdO QaT Qae QaQ Qad QWs Qht.
Import Q9s QKD QbJf SiteTracker QG ProtectedGlobal Qmv QJ.
Import Q0l QSw.
Import Qat QaR QVk QcU.
Import QT QN QU QQ QdH QoT Qa7 QmZ.
Import QZ QkO Qf0 Q7E QaV Qa9 Qap.
Import QsI Qe0 SiteTracker.
Import QpI QcK Qr8 QaM.
Import ProtectedGlobal Qab.
Import QN QRD Q0l QSw Qca Q9s QaT Qmv Qat Qa9 Qae Qad Q9z QT QU QJ QQ QG QcDQ QbJf QWs QxM Q9N QcEC QcE7.
Open Scope N_scope.
  Theorem Yhj0 {F}{ExtraR:word 64->N->Prop}(head s z t':state 64 F)(child:word 64)(rv:panSem.v 64)b ls rt o' body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->QJ.entry_call s(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) -> (forall hp r0,Yn s hp ->YaT s hp r0 ->Yl s msg 152=Word(Yo r0) ->YRc s z(Yo r0)) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals s)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals s)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z))))=(o',t') ->Yah o' ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals s)z)))) ->forall key,rv=ValWord key ->Y7 z bs tx msg fence first(Yk7 owns key) ->Y7 t' bs tx msg fence first(Yk7 owns key).
Proof.
intros M Fr Bo To Fo Enr Er Nz HdrKeep Evu En Run Fin watch J Js Jw key0 Ek0 RTz.
assert(C:code s=Yi)by exact(proj1 M).
pose proof(entry_body _ _ _ _ _ _ C Enr)as Id;change(body1=Ylz)in Id;subst body1.
pose proof Js as((_&_& (hp&a0&b0&H&Al&Cap&_) &Wts) &PLs&_).
pose proof Jw as((_&_&_&Wtw) &_).
destruct(YfWk(set_locals ls1(dec_clock s))z hp rv M H Al Cap Er Nz)as(Erv&Hz&B1&_).
rewrite Erv in Ek0;injection Ek0 as<-.
subst rv.
destruct(evaluate_invariants _ _ _ _ Er)as(Dz&_&_&_).
assert(C2:code(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Er)C).
pose proof(entry_body _ _ _ _ _ _ C2 En)as Idw;change(b=Yh guestFn_warm_address)in Idw;subst b.
destruct(YdG _ _ _ _ ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))C2 En warm_address_lookup eq_refl eq_refl)as(arg&_&V&K).
cbn[eval lookup_kvar set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
destruct(Yhiy s _ _ _ _ _ _ _ _ _ _ _ _ _ PLs)as(r0&S0&Tr0).
assert(Mw:mapped(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z)))))by exact(conj C2(eq_trans Dz(proj2 M))).
assert(Hw:Yn(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yac hp(n2w 24)))by exact Hz.
assert(RTw:Y7(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))bs tx msg fence first(Yk7 owns hp)).
{ pose proof RTz as(hz&_&_&_&Hz0&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz _ RTz Hz0)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))hz Hz0 Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
refine(Yhhu _ t' child o' bs tx msg fence first(Yk7 owns hp)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mw Evu _ Run Fin(proj1(proj2 Jw))RTw(or_introl Bo)(or_introl To)(or_introl Fo)).
intros key r Ha S Tr.
assert(Ek:key=hp)by(unfold Ya in Ha,K;rewrite K in Ha;injection Ha as E;exact(eq_sym E)).
subst key.
assert(Wm:Yl(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))msg 152=Yl s msg 152).
{ unfold Yl;rewrite(Wtw _(or_intror(or_intror(or_intror(or_introl eq_refl))))),(Wts _(or_intror(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
assert(Ar:Yo r=Yo r0)by(rewrite Wm,S0 in S;injection S as Ea;exact(eq_sym Ea)).
assert(Hd:YRc s(set_locals ls(dec_clock(set_var(strlit "rec")(ValWord hp)(set_locals(locals s)z))))(Yo r0))by exact(HdrKeep hp r0 H(Tr0 hp H)S0).
pose proof(YIe s _ hp(Yac hp(n2w 24))r0 r(proj1(Tr0 hp H))(proj1(Tr _ Hw))Ar Hd)as Er0;subst r.
split;[exact Al|split;[exact(Yecu s hp r0 hp(Tr0 hp H)(N.le_refl _))|]].
intros hp' Hp';pose proof(YwQ _ hp'(Yac hp(n2w 24))Hp' Hw)as E;subst hp';exact B1.
Qed.
End QcED.
Module QcEE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY Qas Qau Qgk Qby QaM QY Qab QJ QG QQ QT Qac QaH QfF Qah ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qa6 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac QhI Qan QeI QbY Qab Qat QfS.
Import Qby Qa9 QcH Qaq Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QQ QJ QaV Q8O QT.
Import extra.
Import QT QQ Qab QJ Qat Qjy Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import QaV Qaq Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qan Qah Qa6 Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QeI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qaq QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR Qa6 QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ QY Qab QQ QG QT QaQ.
Import QaR QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q9s QbJf Q0l.
Import QZJ QfO QkY QcK Qb12 Qb3z QkM QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef.
Import QT QJ Qaq QY Qac SiteTracker Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Q9z QG Qan Qah Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import Qa6 QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Q7E.
Import QsI Qe0 SiteTracker.
Import QpI Q0l QaT QeI Qca Qat Qa9 Qmv Qb1Z QaM Qf0 QcH Q9z QbJf QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB Qaw QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht Qac Qah QZJ Qb12 QhA QaV QJ Qaq QaQ QT Qab.
Import ProtectedGlobal.
Import Qap QG Qlc QcK QY QbNT Q9s QxM Q9N QcE8 QcE9 QcED QcEC.
Open Scope N_scope.
  Theorem Yhj1 {ExtraR:word 64->N->Prop} input ctxt s0 k(head sc z t:state 64 HostMemory.HostMemory)(child:word 64)(rv:panSem.v 64)b ls rt o body1 ls1 rt1(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yng sc ->reached Yev st Yng sc ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF)) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->QJ.entry_call sc(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->FLOOKUP(globals(set_var(strlit "rec")rv(set_locals(locals sc)z)))(strlit "ev")=Some(ValWord child) ->QJ.entry_call(set_var(strlit "rec")rv(set_locals(locals sc)z))(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))=(o,t) ->Yah o ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J sc ->exists key,rv=ValWord key/\J t/\Y7 t bs tx msg fence first(Yk7 owns key) /\ (forall a,YcI key 20 a ->YD key 24 a).
Proof.
intros D start Rs Rst Room Sp Keys Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Er Nz Evu En Run Fin watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
assert(Here:YJ Yng(strlit "recover_authority")[Yt4])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
pose proof(Ybz _ sc _ sc _ _ body1 ls1 rt1(reached_root _ _)Here Enr)as Inside.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enr)as Id;change(body1=Ylz)in Id;subst body1.
pose proof(@Yhit _ ExtraR head sc(set_locals ls1(dec_clock sc))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord eq_refl eq_refl eq_refl)as Tr1.
pose proof Js as Js0;pose proof(proj1(proj1(proj2(proj1 Js0))))as Sc0.
assert(J1:J(set_locals ls1(dec_clock sc))).
{ refine(proj1(Tr1(conj Js _)));refine(Yen sc bs tx msg fence first owns _ _(proj1 Sc0));intros b0 len[O|[]];exact O. }
pose proof(proj1(proj1(proj2(proj1 J1))))as Sc1.
destruct(Yhiu input ctxt s0 k head sc z child[Yt4]Ylz ls1 rt1(Some(panSem.Return rv))written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF rv D(reached_trans _ _ _ _ _ _ Rs Inside)(reached_trans _ _ _ _ _ _ Rst Inside)Room Sp Keys Enr Er I eq_refl Nz(proj1 Sc1)Fr Own Pre BsA ArrF BsW Ord J1)as(key&Hk&Erv&Jz&KRz&Words).
pose proof(YI _ _ _ _ Er Ms)as Mz.
assert(Jw:J(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))).
{ refine(proj1(@Yhit _ ExtraR head z(set_locals ls(dec_clock(set_var(strlit "rec")rv(set_locals(locals sc)z))))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mz Pre Ord eq_refl eq_refl eq_refl(conj Jz _))).
refine(Yen z bs tx msg fence first owns _ _(proj1(proj1(proj1(proj2(proj1 Jz))))));intros b0 len[O|[]];exact O. }
pose proof(YfvB start st sc z bsF wsF Ylz ls1 rt1 rv bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child M(Yaa _ _ _ D)Room Sp Keys Rst Rs(proj1(proj2 Js))Enr Er)as HdrKeep.
exists key;split;[exact Erv|split;[|split;[|exact Words]]].
- exact(Yhiz head sc z t child rv b ls rt o Ylz ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw).
- exact(Yhj0 head sc z t child rv b ls rt o Ylz ls1 rt1 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Fr BsO TxO Own Enr Er Nz HdrKeep Evu En Run Fin Js Jw key Erv KRz).
Qed.
End QcEE.
Module QcEF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QbKo QkY Qas Qgk Qby Qaa QaM QY Qab QJ QG QQ QN QT Qac QaH QfF Qah ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv Qbo QKD QHK QbI QVk.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Import Parameters.
Import Qa6 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QhI Qan QeI QbY Qab Qat QfS QbV.
Import Qby Qaa Qb2 Qa9 Qaq Qap Qbv.
Import panSem.
Import QKD Qat QbV Qa9 Qmv QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT QQ Qab QJ Qat Qjy Qbv Qaa Qap Qb2.
Import asm.
Import Qk2 Qlc QaS.
Import list.
Import alist.
Import Base.
Import QT QN QbI QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import QaV Qaq Qac.
Import Qbo Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qan Qah Qa6 Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QeI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef QbI.
Import Classical.
Import QJ Qaq QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qb2 Qbv Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab Qa6 QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QbV Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 QJ QY Qab QQ QG QN QT QaQ.
Import Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe Q7E QiP QhA.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z Qaw QKD Qmv QbV Qat Qa9 QbJX Qab QHK QbJe QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QaS Q9z QG Qan Qah Qdx QpI QaV Qbo QbKU QbKB QEM QbI.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QaS Qa6 QVk QKD QyN Qaw Qah Qdc Qas QjN QdH QoT Qa7 QmZ.
Import QkO Qf0 Q7E Qap QaV.
Import QsI Qe0 SiteTracker QJ.
Import QaM QpI Qmv QT QQ Qac QN Qaa Qab QcK QY QG Q0l Qat QaT Qa9 QeI QbNR QbNL QbNP QbKU QbJe QXv Qaq QbV Qca Q9z Qb2 Qbv Qlq QcE0 QxM Q9N QcE2 QcE7.
Open Scope N_scope.
  Theorem Yhj2 {ExtraR:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ylz(set_locals ls(dec_clock x)) ->reached Yev st Ylz(set_locals ls(dec_clock x)) ->w2n wsF+640<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF)) ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->J t.
Proof.
intros D start Re Rst Room Sp Keys Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydw _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yo(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfjr _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Al8:YaJ(w2n a+8)(globals(set_locals ls(dec_clock x))))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoW:w2n wsF+640<=w2n a)by lia.
assert(Fl:YaX o)by(destruct o;[exact Fin|exact I]).
exact(Yfv3 start _ a wsF M(Yaa _ _ _ D)Re Al8 LoS LoW(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))o t Run Fl). }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yh0 Ylz _ _(proj1 Me)(Yfmq input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cx Enter)o t Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhii _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YwQ _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEF.
Module QcEG.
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
Import alignment.
Import QcC QcF Qat Qau QfS Qae QaT Qa9 QT QJ QZ QaQ QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa QiN Qab Qau Qae QbE QaR QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import QbE Qat Qby QcDx QT QJ QaT Qae Qab Qau Qaa QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qau Qa9 Qat QaT QbE QZ Qaa.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qhl Qat Qau Qa9 QcG Qaa QcF QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QJ Qjy QZ QhI QbY Qab Qat QfS Qa9 QbE Qae Qaa Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qap Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi QcDx QaR Qab QT QJ Qr5 Qef Qas QhA Qau Qat QcF Qae QZ Qa9 Qaa QaT QbE QaQ QcC Q9N.
Open Scope N_scope.
  Theorem Yhj3 {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:Y7 s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->Ydl s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Ydl t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhid off Hoff)as(spec&Member&Eoff).
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Yba s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yo q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot|right];destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
unfold YU,YD in*.
apply Keep;lia.
Qed.
End QcEG.
Module QcEH.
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
Import alignment.
Import QcC Qat QbV Qa0 QfS QaT Qa9 QU QQ QT QJ QZ QaQ QaR QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import QZ QT QU QiN QQ Qab Qbm Qa0 QaR QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import Qa0 Qat QbV Qby QcDx QT QJ QQ QaT Qab QU QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qa0 Qa9 Qat QaT QZ.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import QQ QaX.
Import SourceSemantics.
Import Qbm Qhl Qat Qa9 QcG QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QQ QJ Qjy Qbm QZ QU QhI QbY Qab Qat QfS QbV Qa0 Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qa0 Qbm QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qap Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi QsA QZM QcDx QaR QQ Qab QT QJ Qr5 Qef Qas QhA Qat Qa0 QZ Qa9 QaT QU QaQ Qbm QcC Q9N Qb3o QbV.
Open Scope N_scope.
  Theorem Yhj4 {F}(s t:state 64 F)bs tx msg fence first owns(in_block:bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(if in_block then block_rows++[YaL]else tx_rows) -> (if in_block then True else record_offset row<>16/\record_offset row<>48) ->Yl s(if in_block then bs else tx)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ydl s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Ydl t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QZM.Yne _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YqA _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhid off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:if in_block then True else row<>spec).
{ destruct in_block;[exact I|].
intros E;subst row;destruct Nrow as[N1 N2];destruct Hoff as[E2|E2];rewrite E2 in Eoff;contradiction. }
assert(Sp:Yl s tx(record_offset spec)=Word(Yo kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Ycm2 t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YenP s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcEH.
Module QcEI.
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
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QN QpZ Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA Qe2 QKz Q0I Qb4V Q8w QfO Qb4U Qek QeX Qb4T QbLN QbLO QbLP.
Import words alignment.
Import Qawo QhP Qat Qa9 Qau Qmu QdO Q78 QEf QGd QQ QN QT QJ QU Qae Q2U QaJ.
Import Parameters.
Import Qat Qpl Qa9 Qau Qae QJ QZ Qab QQ QN QT QU QaQ.
Import QBC QaJ QaD QLc Qb3 QKz Qax3 Qek Q0I QqA QbLQ QbLR QbLS QlO Q5u QbLU Qb4W QcDS Qlq QTp.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhj5 {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YwK s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YwK t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YenG s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime&Protected).
pose proof(Yepp s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybl s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YenF s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YYc t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
intros b0 l0 Piece;apply Cov;exact(YxF s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcEI.
Module QcEJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 QdY Qa9 QbE Qb3 Qbi QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qa0 QaT Qbi Qat QcH QMa QaM QaX QhI QbY QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv QDU Qas Qaa Qa0 Qbi QbE QaT Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO QCf Qb3.
Import QfO QdO QaT Qa0 QaQ.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QaR QVk QkY Qht QU QQ QZ Qae QiF Qaa Qad QT Qa7 QaZ Qap Qbe QgI Qab Qa9 Qat QaJ QYL Qhl QaD Qbi QcH Qau QcDT QcDS QbLf QbKu Qs2 QbLj Q9Y QkM QbE QqA Q0I QdY QcC Qbh QcF Qlq QSw QcE3 QcE1.
Open Scope N_scope.
  Lemma Yhj6 {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->exists w,List.In w wl/\Yo w=Yo r.
Proof.
intros W off r Off S;unfold QaD.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yo a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yo a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem Yhj7 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhhv s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(Yhij t top0 top Ht0 Ht)as E0;subst top0.
destruct(YfoG s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhij s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhij s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(Yhij t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YD;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yo it2=Yo mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Yba t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(Yhij s h1 hp Hs1 H)as Ea;pose proof(Yhij t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhij s h hp Hh2 H)as Eh;subst h.
destruct(Yhj6 s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEJ.
Module QcEK.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa Qdq Qbm.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QZ QU QhI QbY Qab Qat QfS QdY Qa9 QbE Qb3 QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qbm QaT Qat QcH QMa QaM QaX QhI QbY QdY Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv QDU Qas Qaa Qdq QbE QaT Qbm Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import QfS QiN.
Import QlO QCf.
Import QdO QaT QaQ.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QVk QkY QU QZ QiF Qa7 QaZ Qap Qbe QgI Qat QYL Qhl Qa9 QcH Qau Qc7 Qb5 QfO QaR QaD QaJ Qas Qb3 Qab Qht QT Qad Qae Qg2 QQ QcDT QcEI Qb8A QjR QbLf Qs2 QbLj Q9Y QkM QbE QqA Q0I QdY QcC Qbh QcF Qlq QSw QDU Qdq Qbm Qaa QcEJ QcE3 QcE1.
Open Scope N_scope.
  Lemma Yhj8 spec:List.In spec(block_rows++[YaL]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem Yhj9 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhj5 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(Yen s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(Yez9 s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhij s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(Yhij t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(Yhj8 spec Bin)as Off.
unfold Yl in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yo mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhij s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(Yhij s h1 hp Hs1 H)as Ea;pose proof(Yhij t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhij s h hp Hh2 H)as Eh;subst h.
destruct(Yhj6 s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEK.
Module QcEL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qmv QJ Q8O QT.
Import lemmas.
Import QT Qab QJ Qat Qjy.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import QdO QaT.
Import SiteTracker ProtectedGlobal.
Import Q0l.
Import QkY Qa7 Qbe QgI.
Import QYL Qhl QKD QVk Qmv QT QiF Qef QJ Qnj Qha QgV Qkb Qab QiP Qat QaQ Qa9 Qap.
Import Parameters.
Open Scope N_scope.
  Lemma YhjA {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->Yjf s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
Qed.
End QcEL.
Module QcEM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qat Qa9 Qmv QZ QJ Q8O QT.
Import lemmas.
Import QT Qab QJ Qat Qjy QZ.
Import alignment.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ QhI QbY Qab Qat QfS Qa9 Qbi QaD Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Qas Qbi QaT.
Import QdO Qat Qa9 QJ QZ Qab QT QaQ.
Import QaD QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import QdO QaT QaQ.
Import SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QVk QkY QZ QiF QT Qa7 QaZ Qap Qbe QgI Qab Qa9 Qat QYL Qhl QaD Qbi.
Open Scope N_scope.
  Lemma YhjB {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->exists w,List.In w wl/\Yo w=Yo r.
Proof.
intros W off r Off S;unfold QaD.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yo a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yo a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
End QcEM.
Module QcEN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 QdY Qa9 QbE Qb3 Qbi QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qa0 QaT Qbi Qat QcH QMa QaM QaX QhI QbY QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv QDU Qas Qaa Qa0 Qbi QbE QaT Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO QCf Qb3.
Import QfO QdO QaT Qa0 QaQ.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QaR QVk QkY Qht QU QQ QZ Qae QiF Qaa Qad QT Qa7 QaZ Qap Qbe QgI Qab Qa9 Qat QaJ QYL Qhl QaD Qbi QcH Qau QcDT QcDS QbLf QbKu Qs2 QbLj Q9Y QkM QbE QqA Q0I QdY QcC Qbh QcF Qlq QSw QcE1 QcE7.
Open Scope N_scope.
  Lemma YhjC {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaD.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->exists w,List.In w wl/\Yo w=Yo r.
Proof.
intros W off r Off S;unfold QaD.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yo a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yo a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
Theorem YhjD {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin OffIn Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhhv s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin(or_introl OffIn)Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &Grow&RCt&FrK).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2).
pose proof(YwQ t top0 top Ht0 Ht)as E0;subst top0.
destruct(YfoG s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)Ix Tin OffIn Slot Fit QKK T Kk V Run)as((_&Ixt) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YwQ s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YwQ s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YwQ t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YD;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yo it2=Yo mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Yba t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YwQ s h1 hp Hs1 H)as Ea;pose proof(YwQ t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YwQ s h hp Hh2 H)as Eh;subst h.
destruct(YhjC s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEN.
Module QcEO.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa Qdq Qbm.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QZ QU QhI QbY Qab Qat QfS QdY Qa9 QbE Qb3 QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qbm QaT Qat QcH QMa QaM QaX QhI QbY QdY Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QjR QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv QDU Qas Qaa Qdq QbE QaT Qbm Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import QfS QiN.
Import QlO QCf.
Import QdO QaT QaQ.
Import QKD QQs SiteTracker ProtectedGlobal Qmv QJ.
Import Q0l.
Import QVk QkY QU QZ QiF Qa7 QaZ Qap Qbe QgI Qat QYL Qhl Qa9 QcH Qau Qc7 Qb5 QfO QaR QaD QaJ Qas Qb3 Qab Qht QT Qad Qae Qg2 QQ QcDT QcEI Qb8A QjR QbLf Qs2 QbLj Q9Y QkM QbE QqA Q0I QdY QcC Qbh QcF Qlq QSw QDU Qdq Qbm Qaa QcE1 QcEN QcE7.
Open Scope N_scope.
  Lemma YhjE spec:List.In spec(block_rows++[YaL]) ->record_offset spec+8<=80.
Proof. intros I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. Qed.
Theorem YhjF {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Bin Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhj5 s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Bin Slot(or_introl(conj Fit QKK))T Kk V Run)as(RCt&FrK).
destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
pose proof(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RC)as ScO.
pose proof(conj(Yen s bs tx msg fence first owns _ Sub(proj1 ScO))(proj2 ScO))as ScB.
pose proof(Yez9 s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret ScB Ix Bin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YwQ s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s bs _ os spec Bl Bin)as(pre&item&post&OsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ios:List.In item os)by(rewrite OsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;left;exact Ios).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&At&_&_&_&_&_&_&_&_&Bl2&_&_&G2&_&_).
pose proof(YwQ t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t bs _ os2 spec Bl2 Bin)as(pre2&mv&post2&OsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t bs(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof(YhjE spec Bin)as Off.
unfold Yl in*;rewrite(Fown bs 80 _ Bo);[exact Slot|].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Am:Yo mv=dst)by(rewrite SlotT in Slot2;injection Slot2 as E5;exact(eq_sym E5)).
assert(Imv:List.In mv((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;left;rewrite OsEq2;apply in_elt).
pose proof(proj1(proj1 G2 mv Imv))as Rmv.
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YwQ s h0 hp H0 H)as E3;subst h0.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst old.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_introl Ios))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv Imv)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YwQ s h1 hp Hs1 H)as Ea;pose proof(YwQ t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YwQ s h hp Hh2 H)as Eh;subst h.
destruct(YhjC s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;left;exact Ios|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEO.
Module QcEP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy QZ QU Qaa Qfu Qbm.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 Qb3 Qbv QaD QaJ Qae Qaa Qau Qap Qb2 Qg7.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qb2 Qbv Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv Qg7 Q7E Qfu Qas Qaa Qa0 QaT Qbm.
Import QfO Qht QdO Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QaR QaJ QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import Qb3.
Import QfO QdO QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import Q0l Qbm.
Import QkY Qht Qa7 QaZ Qbe QgI.
Import QYL Qhl QKD QVk Qmv QaR QT QU QQ Qad QiF Qef QJ Qnj Qha QgV Qae Qkb Qab QiP QZ QaJ Qat QaQ QaD Qa9 QcH Qau Q7E Qfu Qb2 Qbv Qg7 Q9Y QkM Qap Qaa.
Import Parameters.
Import QxM Qb4Z Q9N QcEH QcEO QcEN QcE7.
Open Scope N_scope.
  Lemma YhjG {F}{Ex:word 64->N->Prop}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->Yjf s written second.
Proof.
intros(hp&a0&b0&X&H&Al&Cap&Group&_&Pre&_).
exists hp,a0,b0;split;[exact H|split;[exact Al|split;[exact Cap|]]].
split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg).
Qed.
Lemma YhjH {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):Y7 s bs tx msg f g P ->Y7 t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->Y7 t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Theorem YhjI {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64)(sz:N):YH child ->memaddrs t=memaddrs s ->be t=be s ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) -> (forall x,YcI key sz x ->exists b len,Kx b len/\YD b len x) -> (forall Kx':word 64->N->Prop,Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx' b len) -> (forall x,YcI key sz x ->exists b len,Kx' b len/\YD b len x) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbA s msg ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx' b len) /\ (forall b len a,owns b len \/Kx' b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2)) -> (Y7 s bs tx msg fence first owns ->Yl t tx 32=Yl s tx 32 ->storage_before s tx fence ->storage_before t tx fence) -> (Y7 s bs tx msg fence first owns ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Ydl s tx ->Ydl t tx) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Fr Dm Bm KR Sub QK Step StepS StepR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YwQ s x y Hx Hy);lia).
pose proof(YhjH s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(YrV s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(Yen s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcI key sz x ->exists b len,(Kx b len \/mtrR b len) /\YD b len x).
{ intros x W0;destruct(QK x W0)as(b&len&Kb&C);exists b,len;split;[left;exact Kb|exact C]. }
destruct(Step(fun b len=>Kx b len \/mtrR b len)KR3 QK2 Lay Ix)as(Lt& (Sct&Ixt) &RTt&Frm&High&WarmK&Mono).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof(w2n_lt h1)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite HLm,Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YD;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(YhjG t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[apply(StepS RTs);[|exact StS]|apply(StepR RTs);[|exact RdS]]].
2:{ unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YD;rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YD;destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(Yen t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(YhjH s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhjC s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yl s msg off=Word(Yo w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6r s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yl in*;rewrite(Mw off Off);exact Sw.
- exact(Yfc s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(Yen t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
Theorem YhjJ {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin OffIn Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhjI head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>YhjD s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin OffIn Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yeq0 s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;discriminate)Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhj4 s t bs tx msg fence first owns false spec dst key value ret R0 Tin ltac:(cbn;destruct OffIn as[E|[E|[E|[E|[]]]]];rewrite<-E;split;discriminate)Slot M T Kk V Run S0 P0)).
Qed.
Theorem YhjK {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Bin Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhjI head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>YhjF s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Bin Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yeq0 s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhj4 s t bs tx msg fence first owns true spec dst key value ret R0 Bin Logic.I Slot M T Kk V Run S0 P0)).
Qed.
End QcEP.
Module QcEQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU QZ QQ QJ Q8O QT.
Import lemmas.
Import QT QQ Qaj Qab QJ Qat Qau Qjy QZ QU.
Import alignment.
Import Qaz.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QZ QU Qaj QhI QbY Qab Qaz Qat QfS Qa0 Qa9 QbE Qb3 QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA Qc7 QFD QdO QEC QeO QHD Qkt QbE Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA Qaj QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qa0 QbE QaT.
Import QfO Qht QdO Qat Qa9 Qau QJ QZ Qab QQ QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Qb3.
Import QfO.
Import SiteTracker ProtectedGlobal.
Import Q0l.
Import QkY QgI.
Import QYL Qmv.
Import QiF Qef Qnj QgV Qkb.
Import Qkt Q7E QkM Qap.
Import Qas Qr5.
Import Qb3D.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht.
Import QaR QeO Qab QU QZ QiP QhA QaX QcH.
Import QVk QKD Qaj QbX Qbe Qaz Qhl.
Import Qa9 QaD Qat QaT QbE Qa0 QQ Qau Qc7 QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 Qae2.
Import QeO Qc7 Qkt Qhl QbE.
Import QBM.
Import Qaz QO5.
Import QaR QaD Qa0 Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qau QZ Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import Qa0 QaD QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU QZ Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qcs.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee Qr7 QbDl Qqb.
Import QbDp QXc.
Import QdH QoT.
Import Qf0.
Import Q4G.
Import QAw QeG Qww.
Import QP5.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import Qg2 Qil QiK Qar5.
Import QiB QjF QBh Qj5 QhI QbY QfS QcH QeO Qkt QO5 QBM Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbE Qa0.
Import Qa7 QbM QSF.
Import QbF Qbp QaT Qhl QR6 QAi QQt QRa QcG QbKo QaD Qas Qgk Qby QaH QfF QhA Qc7 Qaz QS7.
Import QVk QZJ QfO Qht QaR QkY QcK Qb12 Qb3z Qbe QkM Qb3 QaM.
Import ProtectedGlobal.
Import Q7E QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker QU QZ.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc Qdx QpI Qaj QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O QbE Qlc QVk QKD Qaz Qdc Qas.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv QcH Q0l QaD Qat Qa0 QaT Qa9 Qb3 QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht QZJ QcK Qb12 Qc7 QhA QJ QaQ QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qap QZ Q7E QeO QxM Q9N QcE8 QcEP.
Open Scope N_scope.
  Theorem YhjL {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YE bs)64 ->w2n(YE bs)+64<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 40 "k",s)=(None,t) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Hi Pre Ord Kw Run KR watch J Js.
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as(h1&os&fs&ws0&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fs _ Tl Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)(YE bs)(proj1 M)Gts Slot Kw Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Se:Yl en tx 40=Word(Yo item))by(change(Yl(Yj en)tx 40=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(EqE:Yx en=Yx s)by exact(f_equal(fun x=>(memory x,globals x))Entry).
destruct(Yhit head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Ord EqE(f_equal memaddrs Entry)(f_equal be Entry)(conj Js KR))as(Je&KRe).
set(Kx2:=fun(b:word 64)(len:N)=>Kx b len \/(b=YE bs/\len=64)).
assert(KR2:Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx2 b len)).
{ refine(Yen en bs tx msg fence first _ _ _ KRe).
intros b len[O|[Kb|(-> & ->)]];[left;exact O|right;exact Kb|left;exact OwnKb]. }
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(QK2:forall x,YcI(YE bs)52 x ->exists b len,Kx2 b len/\YD b len x).
{ intros a(j&Jj& ->);exists(YE bs),64;split;[right;split;reflexivity|].
unfold YD;rewrite(YoW(YE bs)52 j ltac:(pose proof(w2n_lt tx);lia)Jj).
assert(Al:aligned 3(YE bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YE bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YE bs))8 ltac:(discriminate));lia. }
destruct(YhjJ head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx2 bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 40 52 56 8)(Yo item)(YE bs)(n2w 1)rv Me Fr KR2 Sub Member ltac:(cbn;tauto)Se Fit QK2 T K V Body Je)as(Jf&KRf).
assert(KRf1:Y7 fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(Yen fin bs tx msg fence first _ _ _ KRf).
intros b len[O|Kb];[left;exact O|right;left;exact Kb]. }
pose proof(YI _ _ _ _ Body Me)as Mf.
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))Exit).
exact(Yhit head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mf Pre Ord EqX(f_equal memaddrs Exit)(f_equal be Exit)(conj Jf KRf1)).
Qed.
End QcEQ.
Module QcER.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qbi QaD QaJ Qae Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QeH QeB QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QbV QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh QaD Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QeR Qas QbV Qa0 Qbi QaT Qbm Qb5.
Import Qht QeB QdO Qat Qa9 Qbh Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaJ QaD QcC QTp QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import QMF.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf QTp Qht QeB QbLH QcC QQf QcF.
Import QbNJ QeH Qbe QaD Qbm Qbi QaJ QeR Qbh QT QJ QQ Qae Qad Qab QiP QhA QaX Qa0 Qau Qa9 QaT Qat QVk QdY QbV QcDV QcE3.
Open Scope N_scope.
  Lemma YhjM {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhhz X hp kb) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yfur X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yon t h0 dir parts records zones Dir b len P))).
Qed.
Lemma YhjN {F}(t:state 64 F)bs tx msg owns X hp kb:Yj7 t bs tx msg owns(Yhhz X hp kb) ->Yj7 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YD in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma YhjO {F}(t:state 64 F)top X hp kb:YfpC t top(Yhhz X hp kb) ->YfpC t top X.
Proof.
intros C ix N R b len S;apply(Yfur X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcE t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem YhjP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X ->YfpC s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\ Yj7 t bs tx msg owns X/\YfpC t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(Yhij s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Yba s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(YtX s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhhz X hp kb).
assert(RCY:YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(Yhij s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yon s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj7 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(Yhij s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YD;lia. }
assert(IxY:YfpC s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcE s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YD b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YD in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfpD s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(YhjM t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(YhjN t bs tx msg owns X hp kb Covt).
- exact(YhjO t top X hp kb IxCt).
Qed.
Theorem YhjQ {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbA s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(Yhij s h hp H0 H)as E;subst h.
destruct(YhjP s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YyO s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydw s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yo r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YD in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcER.
Module QcES.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qbi QaD QaJ Qae Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QeH QeB QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QbV QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR QcF QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh QaD Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QeR Qas QbV Qa0 Qbi QaT Qbm Qb5.
Import Qht QeB QdO Qat Qa9 Qbh Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaR QaJ QaD QcC QTp QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import QMF.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf QTp Qht QeB QbLH QcC QQf QcF.
Import QbNJ QeH Qbe QaD Qbm Qbi QaJ QeR Qbh QaR QT QJ QQ Qae Qad Qab QiP QhA QaX Qa0 Qau Qa9 QaT Qat QVk QdY QbV QcDV QcE7.
Open Scope N_scope.
  Lemma YhjR {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb:YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yhhz X hp kb) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yfur X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yon t h0 dir parts records zones Dir b len P))).
Qed.
Lemma YhjS {F}(t:state 64 F)bs tx msg owns X hp kb:Yj7 t bs tx msg owns(Yhhz X hp kb) ->Yj7 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YD in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma YhjT {F}(t:state 64 F)top X hp kb:YfpC t top(Yhhz X hp kb) ->YfpC t top X.
Proof.
intros C ix N R b len S;apply(Yfur X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcE t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem YhjU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(owns X:word 64->N->Prop):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X ->YfpC s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\ Yj7 t bs tx msg owns X/\YfpC t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->w2n kb+52<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YwQ s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Yba s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(YtX s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=Yhhz X hp kb).
assert(RCY:YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YwQ s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yon s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj7 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YwQ s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YD;lia. }
assert(IxY:YfpC s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcE s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YD b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YD in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfpD s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(YhjR t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb RCt)|split;[exact Ixt|split]].
- exact(YhjS t bs tx msg owns X hp kb Covt).
- exact(YhjT t top X hp kb IxCt).
Qed.
Theorem YhjV {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64):Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbA s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a)) ->w2n kb+52<=floor ->w2n kb+52<=w2n arr+128 ->w2n kb+52<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+52<=w2n a) ->memory t a=memory s a) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YwQ s h hp H0 H)as E;subst h.
destruct(YhjU s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YyO s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydw s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yo r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YD in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
Lemma YhjW {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YwQ s h hp Ptr H)as E;subst h.
unfold Yi1 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcES.
Module QcET.
Import alignment.
Import Qaz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QhI QbY Qab Qaz Qat QfS Qa9.
Import Qau QaJ Qby QZ Qaa Qg7 Qfu Qks Qb2 Qbv Qap.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv Qad Qae QZ QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qab QJ Qat Qjy QZ Qks Qfu Qbv QaJ Qae Qaa Qau Qap Qb2 Qg7.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas Qaz QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qb2 Qbv Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker Qks.
Import Qab QaR QQ Qfu.
Import QiN QTA QaQ QaT QjJ QCJ QRY QaJ Qau Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Qg7 Q7E Qfu Qas Qaa QaT Qb5.
Import QfO Qht QdO Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QaQ.
Import QaR QaJ Qlq QlO.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import QfO.
Import Qlq.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht.
Import QaR Qab Qaa QZ QiP QhA QaX.
Import QVk QKD QbX Qbe Qio Qaz Qhl.
Import Qa9 Qaj5 Qfu Qat QaT QQ QaJ Qae Qad Qau QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qfu Qae2.
Import Qhl.
Import Qbv.
Import Qio.
Import Qb2 Qaz.
Import QaR Qat Qa9 Qks.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import Qby.
Import QaJ.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe Qap Qau QZ Qa7 Qaa QT QnC QaZ QQ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaJ QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp.
Import Qwz QiK Qil QjF.
Import QoL Qb2.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT Qaa QZ Qap QQ Qbv Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN Qot.
Import Qcs.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee Qr7 QbDl Qqb.
Import QbDp QXc.
Import QdH QoT.
Import Qf0.
Import Q4G.
Import QAw QeG Qww.
Import QP5.
Import QE1 QtL.
Import QiF QgI.
Import QaQ QYL Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import Qg2 Qil QiK Qar5.
Import QiB QjF QBh Qj5 QhI QbY QfS Qio Qa2 Qpy QaZ QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QbM QSF.
Import QbF Qbp QbAR QoL Qfu QaT Qhl QR6 Qaj5 QAi QQt QRa QcG QbKo Qas Qgk Qby QaH QfF QhA Qaz QS7.
Import QaJ QVk Qlq Qb2 Qbv QZJ QfO Qht QaR QkY QcK Qb12 Qb5 Qb3z Qbe QaM.
Import ProtectedGlobal.
Import Q7E Qg7 QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qad SiteTracker Qae Qaa QZ.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qaz Qdc Qas Qg7.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l QaJ Qat QaT Qa9 Qb2 Qbv Qlq QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht Qad Qae Qaa QZJ QcK Qb12 QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import QaZ Qap QZ Q7E QbIN Qaj5 Qio QxM Q9N QcEG QcES QcE7.
Open Scope N_scope.
  Lemma YhjX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbO s msg 152 ->YbO s msg 160 ->w2n(YE bs)+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->YbO t msg 152/\YbO t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 KT Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yl s msg off=Word(Yo r) ->(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf6r s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yl in*;rewrite Keep;[exact Sr|rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
right;rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(Yfc s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjz s hp r b0 len T Seg)as Hb.
pose proof(Ap(YE bs)64 b0 len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg)as Sep.
apply Keep;[lia|unfold YU in Sep;destruct Sep;[right|left];lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
Theorem YhjY {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->YH child ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n written ->w2n written<=w2n second ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n(YE bs))52 ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gl Dm Bm Around KR watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(YhjV s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>YhjW s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a Ho))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply Around;right.
pose proof Fr as(Lo2&Hi2&_);change(2952790016<=w2n child)in Lo2;change(w2n child+280<=2965299200)in Hi2.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Around;right;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
2:{ exact(Yff7 s t bs tx msg fence first _ KR(or_introl OwnKb)Lo Hi Gl Dm Bm Around). }
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n(YE bs)+52<=w2n a)by(intros ax Wax;lia).
exact(Ywj s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm(fun a Wa Ha=>Around a(or_intror(Ab a Wa)))Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm);[rewrite Gl;reflexivity|intros cS LoS HiS;apply Around;right;lia]|apply(Yhj3 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi RdS H Ht(N.le_refl _)Dm Bm);intros ax Ha;apply Around;destruct Ha;[left|right];lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
split;[exact(YdaF s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR RM Lo Hi Gl Dm Bm Around)|].
split;[|exact(YhjX s t bs plR rowsR nR boR arrR tx logR(BuilderKeyBuffer bufR)msg fenceR firstR hR RM HR W152 W160 Hi Dm Bm(fun a _ Ho=>Around a Ho))].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcET.
Module QcEU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX QQJ Qnb Qbe QaYg QT0 Qy0 Qac6 Qaz QD1 Qaj9 Qul QajA.
Import extra.
Import ffi.
Import QT QN QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY QbV Qa9 Qmv QaV QoG Q8O Qab Qat QaB Qjy Qaz.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Import Qak Qaj QQ QaX.
Import SourceSemantics.
Import QaT QfM Qe7 QU Qax Qac Qak Qaj QhI QaB QbY Qab Qaz Qat QfS QbV QdY Qa9 Qb3 QgR Qbi QaD Qap.
Import asm.
Import Qk2 Qlc Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import QaV Qak Qbk Qac.
Import Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qax SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA Qbg Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QJN Qx6 QFD QIp QdO QEC QeO QaT Qbi Qat QMa QaM QaX QfM Qe7 QhI QbY QbV QdY Qa9 Qj8 QhX QmK QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz QcZ Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import Qeu QbX Qkm Qe0 Qqb.
Import Qqf Qbf QD2 QpM QME QEo Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QaB.
Import QiN QTA Qaj QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qbg Qav Qb1K Qb1M Qb1Z Qdc QaM Qax Qak Qh5 Qmv Q7E Qas QbV Qbi QaT.
Import QfO Qht QdO Qac Qat Qa9 QauU Qj8 QJ Qab QQ QN QT QU QaQ QgR.
Import QaR QaD Qb3 QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Qb3.
Import QfO.
Import SiteTracker QaV ProtectedGlobal Qak.
Import Q0l.
Import QkY QgI.
Import QYL Qmv.
Import QiF Qef Qbg Qnj QgV Qkb QiP QgR.
Import QW5 Q7E Qap.
Import Qas Qac Qauj Qr5 Qx6 Q7M QP8 QeO Qb3D.
Import QU Qa7 QmZ Qax Qr7 QaB QaQ Qab Qha.
Import Qas5.
Import Qatg Quw Qeu Qaj QdO QCf Qht.
Import Qaz Qbe.
Import QaR Qe7 QaNv QNn QaNw QaNx QaNz QaO0.
Import Qj8 Qnb.
Import QVk QdY QbV QKD Qhl.
Import Qa9 Qaj4 Qul Qbi Qgo QUw QajT QaD Qat QaT QQ QhX QmK QT QJ QN.
Import Ast HostMemory.
Import Qa2 Qpy QcZ Qbk.
Import QMs QKr Qb3 QgR Qae2.
Import QeO Qhl.
Import QW5.
Import Qaj8 Qaz Q8X.
Import QajY Q4V Qaj9 Qaji QaR Qbi QaD Qat Qa9 QRI QajL Qaj4.
Import QaT.
Import Qajq QbA5 Qby.
Import Qgo Qx1 Qul QUw QajU QbA1 QbA7 QaB QNn Q4E Q3H Qy0.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qav Qak Qdc Qlc Qax QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap Qeu Qa7 QN QT QnC Qbg QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD Qbi QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qj6.
Import QEx Qj5 QaP QR7 Qvr.
Import Qbp.
Import Qb4n Qwz QiK Qil QjF.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import QIv Quw.
Import Qav.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi.
Import QaM Qf2 Qe0 Q0m.
Import QbFQ QaB Qbk.
Import QPP QQh Qow Quj QbX Qak QCu Qcs QtL QVW Qa3 Qab.
Import QaV Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import Qbf QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qax Qdx Qkh Qfp QwK QN QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qcs.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee Qr7 Qeu QbDl Qqb.
Import QbDp QXc.
Import QdH QoT.
Import Qf0.
Import Q4G.
Import QAw QeG Qww.
Import QP5 QNj QbAq Q1g QCn.
Import QUO QE1 QtL QIv.
Import Quw QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import Qg2 Qil QiK Qar5.
Import QiB QjF QBh Qj5 QfM Qe7 QhI QbY QfS Qj8 QeO QhX QmK QW5 Qaj8 Q8X Q4V Qx1 QajY Qa2 Qpy QcZ QgR QMs.
Import QKr.
Import Qbg Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QUw Qgo.
Import QoG Qa7 QbM QSF.
Import QbF Qbp QyM QaT QRI QRH Qul Qak8 Qhl QR6 Qaj4 QajA Qnb QAi QQt QRa QcG QbKo QaD Qas Qgk Qby QaH QfF QhA Qaz QS7.
Import QVk QZJ QfO Qht QaR QkY QcK Qb12 Qbi Qb3z Qbe Qb3 QaM.
Import ProtectedGlobal.
Import QaB Q7E QyN Qbf QnC Qb1Z QKD Qmv QbV Qat Qa9 QbJX Qab Qbk QHK QdY QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qac SiteTracker Qak QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qax Qdc Qav Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE QdY Qjy QgR Qlc QVk QKD Qaz Qdc Qas QaB.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l QaD Qat QaT Qa9 Qb3 Qav QHK QyN QaMx Qax QQ Qdx QaR QkY QfO Qht QbV Qbi Qac QZJ Qbf Qbk QcK Qb12 Qak QhA QJ QaQ Qf2 QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qap Q7E QeO Q4V QoG QaV Q8O QxM Q9N QcEQ QcE8 QcET.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem YhjZ {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run watch J Ps.
pose proof(fun x y Mx Eq Dm Bm Px=>@Yhit _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm Px)as Same.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same s t M Data D B Ps).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Pe:J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ refine(Same s en M Before _(reached_byte_order _ _ _ _ At)Ps).
rewrite(proj2 Me);exact(eq_sym(proj2 M)). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>set(ent:=entry)in*end.
assert(Sk:FLOOKUP(globals ent)(strlit "sk_buf")=Some(ValWord(YE bs)))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)));rewrite Ge;exact Buf).
pose proof(YQ6 ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=YE bs)by(now injection Id).
destruct(YjU ent z _(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around).
assert(Ment:mapped ent)by exact Me.
pose proof(Same en ent Me eq_refl eq_refl eq_refl Pe)as(Jent&KRent).
destruct(evaluate_invariants _ _ _ _ Make)as(Dz&_&Bz&_).
destruct(YhjY head ent z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ment Fr OwnKb Lo Hi KeyArr ArrF KW Ord Gz Dz Bz Around KRent Jent)as(Jz&KRz).
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mz:mapped z)by exact(YI _ _ _ _ Make Ment).
assert(Mu:mapped u)by exact Mz.
pose proof(Same z u Mz eq_refl eq_refl eq_refl(conj Jz KRz))as(Ju&KRu).
assert(Key:Ya u(strlit "k")(YE bs))by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(YhjL head u mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu Fr Sub OwnKb Hi Pre Ord Key Write KRu Ju)as(Jm&KRm).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(Same mid t Mm All D B(conj Jm KRm)).
Qed.
Theorem Yhja {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)r:mapped s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->evaluate(getcode,s)=(r,t) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Good watch J Ps.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YhjZ head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR rv M Fr Sub OwnKb Lo Hi KeyArr ArrF KW Pre Ord Buf Run Ps).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_get_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed(Yh guestFn_get_code)s(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QcEU.
Module QcEV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qaa QaM Qab QJ QG QQ QN QT Qac QaH QfF Qah ProtectedGlobal Qa4.
Import QhA Q2H QS7 QRj QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qac QhI QbY Qab Qat QfS.
Import Qby Qaa Qb2 Qa9 Qap Qbv.
Import panSem.
Import QKD Qat Qa9 Qmv QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT QQ Qab QJ Qat Qjy Qbv Qaa Qap Qb2.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN Qa4 QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QaV Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qah Qef QgV Qow QiB QCa QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QdF QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qa4.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qb2 Qbv Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 QJ Qab QQ QG QN QT QaQ.
Import QaR Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK QdF Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa4 QRj Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QWs QZM QiP QhA.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z QKD Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qac SiteTracker Qaa Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qah Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l Qat QaT Qa9 QbNL Qca QZM Qb2 Qbv Qlq QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH QG.
Import QiB QHK QyN QaMx QRj QQ Qdx QaR QkY QfO Qht Qaa Qac Qah QZJ QcK Qb4R QCa Qb12 QhA QaV QJ QaQ QN QT Qab.
Import ProtectedGlobal.
Import Qap QcDR Q2H QbNR QdF Qa4 QcE0 QxM Q9N QcE2.
Open Scope N_scope.
  Theorem Yhjb {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)(set_locals ls(dec_clock x)) ->QJ.entry_call x(strlit "acct_empty")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Enter Run Fin KRw Fr Pre Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct(YcD x t(strlit "acct_empty")args _ ls rt o Cx ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Y5f(w2n hp)_ t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run I)as(top&Ht&Sp1&Sp2).
destruct(Y5e _ t _ Me(ex_intro _ hp(conj H Al))Run I)as(h2&Hp2&At).
rewrite Ht in Hp2;injection Hp2 as<-.
pose proof(YZZ _ t hp v Me H Cap Run)as Keep.
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals(set_locals ls(dec_clock x)))key).
{ intros key K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbU key _(YbM key 5)(Yh guestFn_acct_empty)(Keys key K)_ t _(proj1 Me)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Band0:forall a,0<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a)by(intros a _ Hi;apply Keep;lia).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
assert(High:scratchStart<=w2n(child+n2w j)%w).
{ rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YVC input ctxt s0 k _ t _ v D Re High Run). }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top 0 Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>match Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C with conj _ Hi=>conj(N.le_0_l _)Hi end) (N.le_0_l _)(N.le_0_l _)(N.le_0_l _)Ord Names Dm Bm Band0)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YBr _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(Y0k _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band0 a(N.le_0_l _)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhii _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(Yne _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEV.
Module QcEW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU QQ QJ QaV Q8O QT.
Import lemmas.
Import QT QQ Qab QJ Qat Qau Qjy QU Qbm.
Import alignment.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qaq.
Import SourceSemantics.
Import Qbm QaT QG Qdt QU Qac QhI QbY Qab Qat QfS Qa9 Qb3 QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import QaV Qaq Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qdt Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qbm QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QdF QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qaq QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas QaT Qbm.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ Qab QQ QG QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Q0l.
Import QgI.
Import QYL Qhl.
Import QiF Qnj QgV Qkb.
Import Q9K.
Import QAi QQt QRa QcG QbKo Qas Qgk Qby QaH QfF QS7.
Import QZJ QfO QkY QcK QdF Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD Qbm QaR Q7E QiP QhA Qdt QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qaq Qac SiteTracker Qca QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc QG Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv QcH Q0l QaD Qat QaT Qa9 Qb3 Qca QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH QG.
Import QiB QHK QyN QaQ QaMx QaV QJ QQ Qdx QaR QkY Qau QfO Qht Qac QZJ Qaq QcK Qb12 QU QT Qab.
Import ProtectedGlobal.
Import Qap QcDa QdF Qdt QhA QxM Q9N QcEP.
Open Scope N_scope.
  Theorem Yhjc {F}{Ex:word 64->N->Prop}(root:prog 64)(head en u z:state 64 F)q xs b ls rt r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(key:word 64):Yhi7 root ->mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->reached root en q u ->YJ q(strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,z) ->Yah r ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock u)) /\Y7(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J z/\Y7 z bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src M Addr Fr Sub Fit QK At Here Enter Run Fin watch J(Js&KR).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_htab_set)in Id;subst b.
destruct(YcD u z(strlit "htab_set")xs _ ls rt r(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
pose proof(Ybz _ en q u _ xs _ ls rt At Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mc.
destruct(YhiA _ en _ Src(proj1 M)Inside)as(field&holder&tab&k&Fd&E).
pose proof Js as((_& (Sc&_) &_&_) &_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
destruct Fd as[->| ->];unfold YF7 in E;cbn[YX8]in E;destruct E as(G&_&Slot&T&Kk&V).
- rewrite Gts in G;injection G as<-.
pose proof(Yhi9 _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(YhjJ head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 8 20 24 32)tab key(n2w 1)v Mc Fr KR Sub ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit QK T Kk V Run Js).
- rewrite Gbs in G;injection G as<-.
pose proof(Yhi9 _ en _ key k Src(proj1 M)Addr Inside Kk)as ->.
exact(YhjK head _ z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR YaL tab key(n2w 1)v Mc Fr KR Sub ltac:(apply in_or_app;right;left;reflexivity)Slot Fit QK T Kk V Run Js).
Qed.
End QcEW.
Module QcEX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qaa QaM QY Qab QJ QG QQ QN QT Qac QaH QfF Qah ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qdc Qeq QdD ProtectedGlobal.
Import Parameters.
Import Qa6 QQ QY QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Import lemmas.
Import Qaw Qac QhI Qan QbY Qab Qat QfS QbV.
Import Qby Qaa Qb2 Qa9 Qaq Qc1 Qap Qbv.
Import panSem.
Import QKD Qat QbV Qa9 Qmv QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT QQ Qab QJ Qat Qjy Qbv Qaa Qap Qb2.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal QY.
Import QaV Qaq Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qeq Qdc QG QdD QLM QDJ QhA QH5 Qan Qah Qa6 QcB Qef Qc1 QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qaq QbX Qkm Qe0 Qqb.
Import QcB Qan Qqf QD2 Qb2 Qbv Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR Qa6 QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan QdD Qeq Qdc QcB QaM Qh5 Qmv Q7E Qas QbV Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 QJ QY Qab QQ QG QN QT QaQ.
Import QaR Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QWs QiP QhA.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z Qaw QKD Qmv QbV Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qaq QY Qac SiteTracker Qaa Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qeq Qdc QdD QG Qan Qah QcB Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Qlc QVk QKD Qaw Qah Qas QdH QoT Qa7 QmZ.
Import QkO Qf0 Q7E Qap QsI Qe0 QaM QpI Qmv Qac Qab QcK Q0l QaR Qat QaT Qa9 QbNL QXv QbV Qca Qb2 Qbv Qlq Qa6 Qbe.
Import QH5 ProtectedGlobal.
Import Q8O QaV.
Import SiteTracker QyN.
Import QT QN QJ QG QQ QY Qdc QdD Qeq Qaq QcB Qan Qaa QiB QaQ Qagw.
Import QbNR QbKm QbNU QbIk QbKk QDJ Qc1 QcE0 QxM Q9N QcE2 QcE7.
Open Scope N_scope.
  Theorem Yhjd {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YxB(set_locals ls(dec_clock x)) ->reached Yev st YxB(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall v,reached(Yh guestFn_ws_get_account_optional)(set_locals ls(dec_clock x))YMO v ->Yb5 v YcZ YcY YG) -> (forall cell,w2n bsF<=w2n cell ->YkB(YlB(w2n cell+8))(set_locals ls(dec_clock x)) ->YfnU(set_locals ls(dec_clock x))cell) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys KL Dec KRw Hc Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YxB)in Id;subst b.
assert(BaseE:base_addr(set_locals ls(dec_clock x))=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as(R&_).
pose proof R as(Bw&_).
destruct(Ydw _ hp _ _ _ R(or_introl(conj eq_refl eq_refl)))as(_&Hw).
change(Yo(auth_row written a0))with written in Bw,Hw;lia. }
destruct(Yfh5 _ t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfvC _ t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ebs:bsF=bs).
{ pose proof(proj1(Keys _ _ Rst))as Kb;rewrite Gbs in Kb;injection Kb as E;exact(eq_sym E). }
subst bsF.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Lo Hi.
assert(Fl8:YkB(YlB(w2n a+8))(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[exact Hi|exact Cap]]).
assert(LoS:w2n YG<=w2n a)by lia.
assert(LoN:w2n nib+64<=w2n a)by lia.
exact(YfnZ _ t a nib o(proj1 Me)LoN LoS(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R)))Fl8 KL(Dec a Lo Fl8)Run Fin). }
pose proof Hc as Cw.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory(set_locals ls(dec_clock x))(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(RTk:Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ destruct(YBr _ bs tx msg fence first hp _ KRw H)as(oK&fK&wK&BlK&TlK&WlK&GK&FrG).
apply(FrG t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(Y0k _ bs tx msg fence first hp _ oK fK wK KRw(or_introl Pre)H GK a C)as(Lo&Hi).
exact(Band a Lo Hi). }
refine(conj _ RTk).
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhii _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YwQ _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEX.
Module QcEY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qad QaM QY Qab QJ QG QQ QN QT Qac QaH QfF Qah ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc Qeq QdD ProtectedGlobal.
Import Parameters.
Import Qa6 QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw Qac QhI Qan Qar QbY Qab Qat QfS.
Import Qby Qa9 Qc1 Qap.
Import panSem.
Import QKD Qat Qa9 Qmv Qad QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT Qad QQ Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qac.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qeq Qdc QG QdD QLM QCr QhA QH5 Qan Qah Qa6 QAl Qyy Qef Qc1 QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR Qa6 QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qan QdD Qeq Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 QJ Qad QY Qab QQ QG QN QT QaQ.
Import QaR QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw QKD Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ QY Qad Qac SiteTracker Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qeq Qdc QdD QG Qan Qah Qdx QpI QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk QKD Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E QsI Qe0 QpI Qmv QcK Q0l QaR Qat QaT Qa9 Qca QH5 Q8O.
Import SiteTracker.
Import Qagw.
Import Qbe.
Import QgM Qwt.
Import QbIk.
Import QbKk QiZ Qgk QdD Qeq.
Import QaCs QbX Qdc Qa6.
Import Qan QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qab QaH.
Import Qac Qdx Qap Qyy QHK QyN.
Import QhA QhI QaM QiB QT Qlc QCr QaMx Qaw Qah QaQ QQ QZJ Qc1 QarB QgV QJ QY QN QaV QG Qad QbKl QAl Qar QbKm.
Import Qap QbNV QcDY QAl QxM Q9N QcEX.
Open Scope N_scope.
  Theorem Yhje {Ex:word 64->N->Prop} input ctxt s0 k(head x t:state 64 HostMemory.HostMemory)(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib sp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YxB(set_locals ls(dec_clock x)) ->reached Yev st YxB(set_locals ls(dec_clock x)) ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy -> (forall v,reached YxB(set_locals ls(dec_clock x))Yw0 v ->YZ v) ->FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Re Rst Room Sp Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Cx:code x=Yi)by exact(proj1 Me).
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YxB)in Id;subst b.
assert(Bs:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(YXh input ctxt s0 k D)as Roots.
pose proof HJ as((_&_&Tb&_) &_);pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
assert(Fl0:YkB(YlB 0)(set_locals ls(dec_clock x)))by(exists hp;split;[exact H|split;[lia|exact Cap]]).
assert(KL:=YfvD start _ M Bs Re).
assert(Nib:forall p u,reached YxB(set_locals ls(dec_clock x))p u ->FLOOKUP(globals u)YRY=Some(ValWord nib))by(intros p u R0;exact(proj2(Keys p u(reached_trans _ _ _ _ _ _ Rst R0)))).
exact(Yhjd input ctxt s0 k head x t child args YxB ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib D Re Rst Room Sp Keys KL(fun cell _ Fl=>YfnY start _ cell M Bs Roots Re Fl Arenas)KRw(Yhi5 start _ t child nib o 0 sp M Bs Roots Re Fr ltac:(lia)ltac:(lia)Nib Fl0 KL Spx SpC Arenas Run Fin)Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
Qed.
End QcEY.
Module QcEZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi Qaq QcK QQt QRa QcG QbKo QkY Qas Qgk Qby QaM Qab QJ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QHK QVk.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qa9 Qaq Qap.
Import panSem.
Import Qat Qa9 Qmv QJ Q8O QT.
Import extra.
Import QT Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qaq.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qaq QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Qas QaT.
Import QdO Qat Qa9 QJ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qbe QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qaq SiteTracker.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 QsI Qe0 QpI Qmv QcK Q0l Qat QaT Qa9 Q8O.
Import SiteTracker.
Import Qbe.
Import QgM Qwt.
Import QiZ Qgk.
Import QaCs QbX Qdc.
Import QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdx Qap QHK QyN.
Import QhA QhI QaM QiB QT Qlc QaMx QaQ QZJ QarB QgV Qaq QJ.
Import Qap QbKn.
Open Scope N_scope.
  Lemma Yhjf q xs:YJ q(strlit "ws_get_account_optional")xs ->Yfna q=true.
Proof. destruct q;cbn[YJ];try contradiction;intros[->_];apply bool_decide_spec;reflexivity. Qed.
End QcEZ.
Module QcEa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qad QaM Qdg QY Qab Qaj QJ Qaf QG QQ QT QaH QfF Qah Qai ProtectedGlobal.
Import QhA Qan QS7 QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qai.
Import words.
Import QT QJ Qaf QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Import lemmas.
Import Qaw Qaj QhI Qan Qar QbY Qab Qat QfS.
Import Qby Qa9 Qaq Qc1 Qap.
Import panSem.
Import QKD Qat Qa9 Qmv Qad QQ QJ QaV Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qaq Qaf.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qar SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QCr QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QHL QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 Qcc QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qaq Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker.
Import Qab QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qaf Qat Qa9 QJ Qad QY Qab QQ QG QT QaQ.
Import QaR QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw QKD Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qaf Qaq QY Qad SiteTracker Qca.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qan Qah Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk QKD Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E QsI Qe0 QpI Qmv QcK Q0l QaR Qat QaT Qa9 Qca QH5 Q8O.
Import SiteTracker.
Import Qagw.
Import Qbe.
Import QgM Qwt.
Import QbIk QHL.
Import QbKk QiZ Qgk.
Import Qcc.
Import QaCs QbX Qdc Qa6.
Import Qan QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qdx Qap Qdg QHK QyN.
Import QhA QhI QaM QiB QT Qlc QCr QaMx Qaw Qah QaQ QQ QZJ Qc1 Qai QarB Qaf QgV Qaq QJ QY QaV QG Qad Qar QbKm.
Import Qap QbKn QxM Q9N QcEZ QcEY.
Open Scope N_scope.
  Theorem Yhjg {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en x t depth after:state 64 HostMemory.HostMemory)q(child:word 64)args b ls rt o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth root en ->reached Yev st root en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached root en q x ->YJ q(strlit "ws_get_account_optional")args ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->QJ.entry_call x(strlit "ws_get_account_optional")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o ->lower<=clock t ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRw Enter Run Fin Time Fr Own Pre BsA ArrF BsW Ord watch J HJ.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Bs:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(Ybz _ en q x _ args b ls rt At Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YxB)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _ Re Inside)as ReW.
pose proof(reached_trans _ _ _ _ _ _ Rst0 Inside)as RstW.
assert(Arenas:forall v,reached YxB(set_locals ls(dec_clock x))Yw0 v ->YZ v).
{ intros v Visit.
pose proof(Yxt _ _ _ _ Visit)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yld YJK start v Yw0 lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M Bs U P eq_refl(reached_trans _ _ _ _ _ _ ReW Visit)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yfnc start after depth x child q(proj1 M)AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(Yhjf q args Here))as(sp&Spx&SpC).
exact(Yhje input ctxt s0 k head x t child args YxB ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib sp D ReW RstW Room Sp0 Keys BsH Arenas Spx SpC KRw Enter Run Fin Fr Own Pre BsA ArrF BsW Ord HJ).
Qed.
End QcEa.
Module QcEb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas QfA Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QaU QJ Qaf QG QQ QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan QS7 QZJ QbK Qb3 Qap QyN Qmv Qbo QKD QHK QVk.
Import alignment.
Import QaU Qai.
Import words.
Import QT QJ Qaf QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QhI Qan QbY Qab Qat QfS.
Import Qby Qb3 QaD Qa9 QcH Qaq Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QQ QJ QaV Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV QbK Qaq Qac Qaf.
Import Qbo Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QaU QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR Qdb QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qaq QU Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf Qbf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QEH QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT Qawt.
Import QfO Qb4T Qht QdO Qaf Qac Qawp Qb52 Qat Qa9 Qau QJ Qad QY Qab QQ QG QT QU QaQ Qb53.
Import QaR QaD Qb3 QcH Qb54 QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l QSw.
Import Qdg QbK QZJ QUz QfO QkY QfA QcK Qb12 Qb3z QkM Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN Qbf QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qdb Qf5 Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qaf Qaq QY Qad Qac SiteTracker Qca QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qan Qah Qdx QpI Qaj QaV Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Qb7l QVk QKD Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E QsI Qe0 QpI Qmv QcH QcK Q0l QSw QaD Qau QaR Qat QaT Qa9 Qb3 Qca QH5 Q8O.
Import SiteTracker.
Import Qagw.
Import Qbe.
Import QgM Qwt.
Import QbKk QiZ Qgk.
Import QaCs QbX Qdc Qa6.
Import Qan QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import QbK Qac Qf5 Qdx Qbf Qdb Qbo Qap Qdg QHK QyN.
Import QhA QhI QaM QiB QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB Qaf QgV Qaq QJ QY QaV QG Qad QbKm.
Import Qqb.
Import Qa7 Qbe QgI.
Import QYL Qhl QSw QKD QVk Qmv QiF Qef Qnj Qai Qha QgV Qkb QiP QcH Qa9 Qat Q7E QkM.
Import Q9K QaD Qb3 Qas QaT QaQ.
Import QkY QfA Qau QfO Qht Qah QZJ Qb12.
Import Qap.
Import QhA.
Import Qdx QbK Qbf Qdb Qaj Qab QY QJ Qaq Qbo QaV Qf5 QQ QG Qaf Qac Qby QcG QaR QU QT Qad ProtectedGlobal QcK.
Import QcDa QcDZ Qb4B QUz QaU QxM Q9N QcEV QcEW QcEa QcE8.
Open Scope N_scope.
  Theorem Yhjh {ExtraR:word 64->N->Prop}(root:prog 64)input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):Yhi7 root ->Yfm YmL(Yep7 Yhi6 7)root=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth root en ->reached Yev st root en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(root,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Src Checked D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(Yhit head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Leaves:forall q f xs u b ls rt o z,Yhi6 f=true ->reached root en q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,z) ->Yah o ->lower<=clock z ->Q call ->Q z).
{ intros q f xs u b ls rt o z Leaf At Here Enter call Ev Flow Cut Live.
unfold Yhi6 in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Setter|Empty]|Ws];apply bool_decide_spec in Setter||apply bool_decide_spec in Empty||apply bool_decide_spec in Ws.
- subst f;exact(Yhjc root head en u z q xs b ls rt o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key Src Men Addr Fr Sub Fit QK At Here Enter Ev Flow Live).
- subst f;pose proof(Ybz _ en q u _ xs b ls rt At Here Enter)as Inside.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re At))as Cu.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct Live as(Jc&KRc).
exact(Yhjb input ctxt s0 k head u z child xs _ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR D(reached_trans _ _ _ _ _ _ Re Inside)Enter Ev Flow KRc Fr Pre Ord Jc).
- subst f;destruct Live as(Jc&KRc).
exact(Yhjg root input ctxt s0 k head en u z depth after q child xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib lower D AtD Eqd Lay RD Rst0 U P At Here Room Sp0 Keys BsH KRc Enter Ev Flow Cut Fr Own Pre BsA ArrF BsW Ord Jc). }
assert(Plan:Yez root en Q root).
{ apply(Y3E root en Q YmL(Yep7 Yhi6 7)root Men Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Men At)as Ms.
exact(Same s z Ms(YdJ no_reads Yh3 p Pure s z o(proj1 Ms)Ev)Dm Bm Live).
- intros site f args Good Here x body ls rt o z At Live Enter Ev Flow.
pose proof(Ybz root en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yep8 root en Q lower Yhi6 Men Same Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia) (Same x(set_locals ls(dec_clock x))(path_mapped _ _ _ _ Men At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
assert(Fl:YaX r)by(destruct r;[exact Fin|exact I]).
exact(Plan en r t(reached_root _ _)Pen Run Fl).
Qed.
End QcEb.
Module QcEc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qah Qgr QmN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QN QQ Qgk QaH QJ QY Qa3 QaP Qab QU QaD.
Import Qap Qac FrameIterationWork Qaj.
Import Parameters.
Import Qbp Qaq QaX Qcs Qef.
Import SourceSemantics.
Import Qai.
Import Q1E Qah QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QaV QbK Qaq QbD0.
Import lemmas.
Import Qqf QbD6 Qjy Qaeg Qarr Qee.
Import Qe0 SiteTracker.
Import QbDC Qa3 Qbo QT QU QgI Qf0 QaM QQ Qr7 Qbe.
Import ProtectedGlobal.
Import QN QaQ Qad.
Import alignment.
Import Qan Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbK QY Qqb QN QT QJ QG QQ QaT Qad Qab QU QiP QhA QcH QaX Qau Qbf Qaj Qac QbX Qbe Qaz.
Import extra.
Import QT QN QY QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qmv QaV Q8O Qr8 Qjy.
Import QaU Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Qa6 QQ QY QaX Qad Qaq Qah QaT QG QU Qac Qaj QhI Qan QbY Qab Qaz Qat QfS Qa9 Qb3 QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV QbK Qaq Qac.
Import Qbo Qaj Qbf Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QaU QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR Qdb QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qaq QbX Qkm Qe0 Qqb.
Import Qqf Qbf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qhl.
Import SiteTracker.
Import Qa6 QEH.
Import QiN QTA Qaj QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT Qawt.
Import QfO Qb4T Qht QdO Qac Qawp Qb52 Qat Qa9 Qau QJ Qad QY Qab QQ QG QN QT QU QaQ Qb53.
Import QaR QaD Qb3 QcH Qb54 QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Qb3.
Import QfO.
Import SiteTracker QaV ProtectedGlobal.
Import Q0l.
Import QkY QfA QgI.
Import QYL QSw Qmv.
Import Qdb QiF Qef Qnj QgV Qkb QiP.
Import Q7E QkM Qap.
Import Qas Qac Qr5 Q6A Qb3D.
Import QU Qa7 QmZ Qr7 QaQ Qab Qha.
Import QY Qas5.
Import Qatg Qaj QdO QCf Qht QQf.
Import Qaz Qbe.
Import QaR QcH.
Import QVk QKD Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qaq Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy Qdb.
Import QMs QKr Qb3 Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 QaYQ Qc1.
Import Qby.
Import QbK.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import Qaq QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap Qau Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QV0.
Import QEx.
Import QR7 Qvr.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G.
Import QF7 Qa3C.
Import QPT.
Import Qaeg Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import QdH QoT.
Import Qf0.
Import Q4G.
Import QAw QeG Qww.
Import QP5.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh Qbu.
Import Qg2 Qil QiK Qar5.
Import QiB QjF QBh Qj5 Qa6 QhI QbY QfS QcH Qc1 Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QbM QSF.
Import QbF Qbp QaT Qhl QR6 QAi QQt QRa QcG QbKo QaD Qas Qgk Qby QaU QaH QfF Qai QhA Qaz QS7.
Import QVk Qdg QbK QZJ QUz QfO Qht QaR QkY QfA QcK Qb12 Qb3z Qbe QkM Qb3 QaM.
Import ProtectedGlobal.
Import Q7E QyN Qbf QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qdb Qf5 Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef Qr8.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qca QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc QG Qan Qah Qdx QpI Qaj QaV Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Qb7l QVk QKD Qaz Qas QsI Qe0 QpI Qmv QcH Qr8 Q0l QSw QaD Qat QaT Qa9 Qb3 Qca.
Import QHK.
Import QaR QkY QfA Qau QfO Qht Qb4B QUz QaU QcK Qb12 Qbo QhA.
Import Qab.
Import Qap Q7E QcDX Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qf5 Qdb Qbf Qdx QbK Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV Qaq QJ QY QN QaV QG Qad QbKm.
Import Qap Q9K QaD Qb3 Qas QaT Qau.
Import QhA.
Import Qdx QbK Qbf Qdb Qaj Qab QY QJ Qaq Qbo QaV Qf5 QQ QG Qac Qby QcG QaR QU QN QT Qad ProtectedGlobal QcK.
Import QcDa QcDb Qb4B QUz QaU Qr8 QcDc QxM Q9N QcEU QcEb QcE8.
Open Scope N_scope.
  Lemma Yhji {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaX o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaX r ->R t.
Proof.
intros Ms At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
pose proof(YI _ _ _ _ B Ms)as Mu.
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-.
pose proof(YI _ _ _ _ Z Mu)as Mz.
match goal with|-R ?endp=>exact(RS z endp Mz eq_refl eq_refl eq_refl(Tail v u z o B AtT Z Flow))end.
- pose proof(YI _ _ _ _ B Ms)as Mu.
injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp Mu eq_refl eq_refl eq_refl(Raised exn u B))end.
Qed.
Theorem Yhjj {ExtraR:word 64->N->Prop} input ctxt s0 k(head en t depth after:state 64 HostMemory.HostMemory)r(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth(Yh guestFn_validate_authorization_checks)en ->reached Yev st(Yh guestFn_validate_authorization_checks)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+64<=w2n written -> (forall p u,reached(Yh guestFn_validate_authorization_checks)en p u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YE bs))) ->evaluate(Yh guestFn_validate_authorization_checks,en)=(r,t) ->Yah r ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll Run Fin Time watch J Pen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RD)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Men.
set(root:=Yh guestFn_validate_authorization_checks)in*.
set(Q:=fun s:state 64 HostMemory.HostMemory=>J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(@Yhit _ ExtraR head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord Eq Dm Bm). }
assert(Fl:YaX r)by(destruct r;[exact Fin|exact I]).
assert(At0:reached root en(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail)en)by(unfold root;rewrite<-validate_shape;apply reached_root).
pose proof Run as Run0;unfold root in Run0;rewrite validate_shape in Run0.
refine(Yhji Q Same root en(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail en t r Men At0 _ Run0 Fl).
intros b ls rt Enter.
pose proof(Ybz _ en _ en _ _ b ls rt At0 ltac:(split;reflexivity)Enter)as Inside.
assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdG en(strlit "get_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Men)Enter Lk eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
assert(Pcall:Q(set_locals ls(dec_clock en)))by exact(Same en(set_locals ls(dec_clock en))Men eq_refl eq_refl eq_refl Pen).
assert(Callee:forall o u,evaluate(Yh guestFn_get_account,set_locals ls(dec_clock en))=(o,u) ->Yah o ->Q u).
{ intros o u Ev Good.
pose proof(YaP _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(Yhjh(Yh guestFn_get_account)input ctxt s0 k head _ u depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Inside)(reached_trans _ _ _ _ _ _ Rst0 Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Good ltac:(lia)Pcall). }
split.
- intros v u z o Ev AtT Z Flow.
pose proof(Callee _ _ Ev I)as Qu.
pose proof(YI _ _ _ _ Ev(path_mapped _ _ _ _ Men Inside))as Mu.
set(e1:=set_var(strlit "a")v(set_locals(locals en)u))in*.
assert(Me1:mapped e1)by exact Mu.
pose proof(Same u e1 Mu eq_refl eq_refl eq_refl Qu)as Qe1.
assert(LeavesC:forall q f xs x b0 ls0 rt0 o0 z0,YhiC f=true ->reached validate_tail e1 q x ->YJ q f xs ->QJ.entry_call x f xs b0 ls0 rt0 ->let call:=set_locals ls0(dec_clock x)in evaluate(b0,call)=(o0,z0) ->Yah o0 ->0<=clock z0 ->Q call ->Q z0).
{ intros q f xs x b0 ls0 rt0 o0 z0 Leaf Atq Hq En0 call Ev0 Fl0 _ Live.
apply bool_decide_spec in Leaf;subst f.
pose proof(Ybz _ e1 q x _ xs b0 ls0 rt0 Atq Hq En0)as In0.
pose proof(reached_trans _ _ _ _ _ _ AtT In0)as Full.
pose proof(path_mapped _ _ _ _ Men Full)as Mc.
pose proof(entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Me1 Atq))En0)as Id;change(b0=Yh guestFn_get_code)in Id;subst b0.
exact(Yhja head call z0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o0 Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord(SkAll _ _ Full)Ev0 Fl0 Live). }
assert(Plan:Yez validate_tail e1 Q validate_tail).
{ apply(Y3E validate_tail e1 Q YmL(Yep7 YhiC 7)validate_tail Me1 Same).
- intros p Pure s o1 z1 Atp Live Ev1 Flow1;destruct(evaluate_invariants _ _ _ _ Ev1)as(Dm&_&Bm&_).
pose proof(path_mapped _ _ _ _ Me1 Atp)as Ms.
exact(Same s z1 Ms(YdJ no_reads Yh3 p Pure s z1 o1(proj1 Ms)Ev1)Dm Bm Live).
- intros site f args Good Here x body ls1 rt1 o1 z1 Atx Live En1 Ev1 Flow1.
exact(Yep8 validate_tail e1 Q 0 YhiC Me1 Same LeavesC 7 _ _ _ _ _ _ _ _ _ Good Atx Here En1 Ev1 Flow1(N.le_0_l _) (Same x(set_locals ls1(dec_clock x))(path_mapped _ _ _ _ Me1 Atx)eq_refl eq_refl eq_refl Live)).
- exact validate_tail_checked. }
exact(Plan e1 o z(reached_root _ _)Qe1 Z Flow).
- intros ex u Ev;exact(Callee _ _ Ev eq_refl).
Qed.
End QcEc.
Module QcEd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF Qah Qai ProtectedGlobal.
Import QhA Qan Qaz QS7 Qak QZJ Qb3 Qap QyN Qmv Qbo QKD QHK QVk.
Import alignment.
Import Qaz QaU Qai.
Import words.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qa6 Qak Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qac Qak Qaj QhI Qan QeI QbY Qab Qaz Qat QfS.
Import Qby Qb3 QaD Qa9 QcH Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv Qad QQ QJ QaV Q8O QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qat Qr8 Qjy QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qak Qac.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qwy Qq3 Qwj QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qvq Qbe Qc0 SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QaU QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QeI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QNF QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel QIS LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 Qc0 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qc0 Qqb.
Import Qan Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qc0 Qdc QaM Qak Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ Qad QY Qab QQ QG QN QT QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q9s QbJf Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qaz Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef Qr8.
Import QN QT QJ QY Qad Qac SiteTracker Qak.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qc0 Qdc Q9z QG Qan Qah Qdx QpI Qaj QaV Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import Qa6 QVk QKD Qaz Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Q7E.
Import QsI Qc0 Qe0 SiteTracker.
Import QpI QbK1 Qr8 Q0l QaD QaT Qb3 QeI Qat Qa9 Qmv Qb1Z QaM Qf0 QcH Q9z QbJf QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB Qdg QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht Qac Qah QZJ Qb12 Qak Qbo QhA QaV QJ QaQ QN Qaj QT Qab.
Import ProtectedGlobal.
Import Qap QG Qlc QcK QaU QY Qad Q9s.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN Qgk QaH QJ QY Qa3 QaP Qab Qak.
Import Qap Qac FrameIterationWork Qaj.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qvq Qbo Qf0 QaM Qr7.
Import Qwy Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 Qak QbX Qqb QaV.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR Qaj QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO QY Qaz Qas Qab Qac QaQ Qr5 Qbe QcH Qb3D.
Import Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 QeI Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import QY Qan Qak Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe Qap Qau Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QV0.
Import Qmv Qjy Qr8.
Import QEx.
Import QR7 Qvr.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import Qbo QjF QBh Qj5 QaU QaX QbY QfS Qa9 QcH Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 QbM QSF.
Import QbF Qbp QaD QaT Qat Qau Qb3 Qaz Qhl QR6 Q7E QeI Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import Q9z SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB QT Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV QJ QY QN QaV QG Qak Qad QbKm.
Import Qap Q9K QaD Qb3 Qas QaT Qau.
Import QhA.
Import Qdx Qab Qbo QaV QQ QG Qac Qby QcG QaR QN QT ProtectedGlobal QcK.
Import Qad QtK QEr QEM QJ QY Qak QcDc QcDd Q9s Qjy Qaj Qmv QaU Qr8.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDe QbIs QcDc Qak Qr8 QcDs QxM Q9N QcEE QcE8 QcEF QcEc.
Open Scope N_scope.
  Theorem Yhjk input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YFl s ->reached QG.entry_call start Yev st ->reached Yev st YFl s ->reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth YFl s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached YFl s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+64<=w2n written ->forall o,evaluate(YFl,s)=(o,t) ->YaX o ->lower<=clock t ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t.
Proof.
intros D start Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o Run Flow Time watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhit _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
pose proof(@warm_safe HostMemory.HostMemory)as Safe.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)))by(vm_compute;reflexivity).
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
pose proof Run as Run0.
destruct selection_ast as(A&B&C&Dd&E&G).
rewrite A in Run;destruct(YhiY _ _ _ _ _ Run Flow)as[(_& ->)|(w1&_&_&Edge1&Next)];[exact Js|].
rewrite B in Next;destruct(YhiY _ _ _ _ _ Next Flow)as[(_& ->)|(w2&_&_&Edge2&Capture)];[exact Js|].
assert(Path:lreach YFl s Yng s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
pose proof(Y8 _ _ _ _ Path)as R0.
rewrite C in Capture.
refine(YhiB J SameJ YFl s(strlit "rec")One(strlit "recover_authority")[Yt4]YflI s t o Ms ltac:(rewrite<-C;exact R0)_ Capture Flow).
intros b ls rt Enr.
pose proof Enr as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
pose proof(Ybz _ s Yng s _ _ Ylz ls rt R0 ltac:(rewrite C;split;reflexivity)Enr)as Rrec.
pose proof(path_mapped _ _ _ _ Ms Rrec)as Mrec.
assert(RecJ:forall o0 u,evaluate(Ylz,set_locals ls(dec_clock s))=(o0,u) ->Yah o0 ->J u).
{ intros o0 u Ev Fin0.
exact(Yhj2 input ctxt s0 k head s u child[Yt4]Ylz ls rt o0 written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel Rrec)(reached_trans _ _ _ _ _ _ Rtl Rrec)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Enr Ev Fin0 Fr Own Pre BsA ArrF BsW Ord(SameJ s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Js)). }
split.
2:{ intros ex u Ev;exact(RecJ _ u Ev eq_refl). }
intros v u z o1 Ev Rt Et Fl1.
pose proof(YI _ _ _ _ Ev Mrec)as Mu.
set(mid:=set_var(strlit "rec")v(set_locals(locals s)u))in*.
assert(Mmid:mapped mid)by exact Mu.
pose proof(SameJ u mid Mu eq_refl eq_refl eq_refl(RecJ _ u Ev Logic.I))as Jmid.
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some v)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Dd in Et;destruct(YhiY _ _ _ _ _ Et Fl1)as[(_& ->)|(w3&V3&Nz3&Edge3&Sq)];[exact Jmid|].
assert(NzV:v<>ValWord(n2w 0)).
{ intros ->.
assert(V0:eval mid(YflF YflI)=Some(ValWord(n2w 0)))by(rewrite rec_guard;cbn[eval lookup_kvar];rewrite Rec;vm_compute;reflexivity).
rewrite V0 in V3;injection V3 as Ew;exact(Nz3(eq_sym Ew)). }
pose proof(reached_child _ _ _ _ _ _ Rt ltac:(rewrite Dd;exact(Ys6 _ _ _ _ Edge3)))as R2.
destruct(YdI4 _ _ _ _ _ Sq)as[(r& -> &Wr)|(check&Warm&Ck)].
{ exfalso;destruct r as[| | | |rv|tag ex|ev];cbn[YaX Yah]in Fl1;try contradiction.
- exact(QbIs.standalone_no_return mid z _ _ rv ltac:(unfold YTm in Wr;exact Wr)).
- subst tag;exact(Safe mid z ex(proj1 Mmid)Wr). }
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeO kk(YTm,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhj1 input ctxt s0 k head s u zw child v bw lsw rtw(Some(panSem.Return vw))Ylz ls rt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtl R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Ev NzV(EvAll _ _ Rt)Enw Bodyw Logic.I Js)as(key0&Ek&Jw&KRw&Words).
subst v.
set(Q:=fun x:state 64 HostMemory.HostMemory=>J x/\Y7 x bs tx msg fence first(Yk7 owns key0)).
assert(Same:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 ->Q x0 ->Q y0).
{ intros x0 y0 Mx Eq Dm Bm;exact(@Yhit _(fun _ _=>False)head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcI key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YD b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
rewrite E in Ck.
refine(YhiB J SameJ YFl s(strlit "ok")One(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")]YflJ check z o1 Mc ltac:(rewrite<-E;exact R3)_ Ck Fl1).
intros fn ll shape Env.
destruct(YdG check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof(Ybz _ s Y9B check _ _ _ ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
pose proof(reached_trans _ _ _ _ _ _ Rtl Rv)as RtV.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YE bs))).
{ intros p0 u0 Rr;pose proof(reached_trans _ _ _ _ _ _ RtV Rr)as Ru.
exact(YhiD input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
assert(ValJ:forall r y,evaluate(Yh guestFn_validate_authorization_checks,env)=(r,y) ->Yah r ->J y).
{ intros r y RunV Fin.
pose proof(YaP _ _ _ _ Rv)as Clock;pose proof RunV as RunV1;unfold env in RunV1,Clock;rewrite Run0,RunV1 in Clock;cbn[snd]in Clock.
exact(proj1(Yhjj input ctxt s0 k head env y depth after r child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV Fin ltac:(lia)Qv)). }
split.
2:{ intros ex y RunV;exact(ValJ _ y RunV eq_refl). }
intros vv y z2 o2 RunV Rt2 Et2 Fl2.
pose proof(ValJ _ y RunV Logic.I)as Jy.
pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
set(last:=set_var(strlit "ok")vv(set_locals(locals check)y))in*.
assert(Ml:mapped last)by exact My.
pose proof(SameJ y last My eq_refl eq_refl eq_refl Jy)as Jl.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)YflJ ltac:(vm_compute;reflexivity)last z2 o2(proj1 Ml)Et2)as Df.
destruct(evaluate_invariants _ _ _ _ Et2)as(Dfm&_&Bfm&_).
exact(SameJ last z2 Ml Df Dfm Bfm Jl).
Qed.
End QcEd.
Module QcEe.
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
Import alignment.
Import QcC QcF Qat QbV Qau QfS Qae QaT Qa9 QT QJ QZ QaQ QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import QZ QT Qaa QiN Qab Qau Qae QbE QaR QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import QbE Qat QbV Qby QcDx QT QJ QaT Qae Qab Qau Qaa QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qau Qa9 Qat QaT QbE QZ Qaa.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae.
Import SourceSemantics.
Import Qhl Qat Qau Qa9 QcG Qaa QcF QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QJ Qjy QZ QhI QbY Qab Qat QfS QbV Qa9 QbE Qae Qaa Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qap Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi QcDx QaR Qab QT QJ Qr5 Qef Qas QhA Qau Qat QcF Qae QZ Qa9 Qaa QaT QbE QaQ QcC Q9N QbV.
Open Scope N_scope.
  Theorem Yhjl {F}(s t:state 64 F)bs tx msg fence first owns kb len0 hp top:Y7 s bs tx msg fence first owns ->owns kb len0 ->w2n kb+len0<=w2n tx ->w2n tx+72<=w2n hp ->Ydl s tx ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n kb \/w2n kb+len0<=w2n a ->memory t a=memory s a) ->Ydl t tx.
Proof.
intros(h&os&fs&ws&Hp&_&_&Bt&Tf&_&_&_&_&_&_&Tx&_&Gr&_)Own TxHi TxHp(hq&Hq&Rd)H Ht Le Dm Bm Keep.
pose proof(eq_trans(eq_sym Hq)H)as Eq0;injection Eq0 as<-.
pose proof(w2n_lt hq)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists top;split;[exact Ht|].
intros off Hoff;destruct(Rd off Hoff)as(row&Slot&Ready).
destruct(Yhid off Hoff)as(spec&Member&Eoff).
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
rewrite Eoff in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=row).
{ apply(Yba s h hq q row Rq(YaQ s hq row Ready)).
change(Yl s tx off=Word(Yo q))in Field;congruence. }
subst q.
exists row;split.
- unfold Yl in*;rewrite Keep;[exact Slot| |right];destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia.
- apply(ready_frame s t hq top row Ready Le Dm Bm).
intros b len a Seg C.
pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Ydw s hq row b len Ready Seg)as(_&SpH).
unfold YU,YD in*.
apply Keep;lia.
Qed.
End QcEe.
Module QcEf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas QfA Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan Qaz QS7 QZJ Qb3 Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaz QaU Qai.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QhI Qan QeI QbY Qab Qaz Qat QfS.
Import Qby Qb3 QaD Qa9 QcH Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QQ QJ Q8O QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qat Qr8 Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 Qwj QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qc0 SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QaU QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QeI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QNF QjJ Qg2 QMA QaC QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel QIS LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 Qc0 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qc0 Qqb.
Import Qan Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker QaC Qac.
Import Qab QaD Qb3 QaR Qa6 QEH QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qc0 Qdc QaM QaC QaZ Qh5 Qmv Q7E Qas QaT Qawt.
Import QfO Qb4T Qht QdO Qac Qawp Qb52 Qat Qa9 Qau QJ Qad QY Qab QQ QG QN QT QU QaQ Qb53.
Import QaR QaD Qb3 QcH Qb54 QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q9s QbJf Q0l QSw.
Import Qdg QZJ QfO QkY QfA QcK Qb12 Qb3z QkM Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaC QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qaz Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef Qr8.
Import QN QT QJ QY Qad Qac SiteTracker QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qc0 Qdc Q9z QG Qan Qah Qdx QpI Qaj QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qb7l.
Import Qa6 QVk QKD Qaz Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Q7E.
Import QsI Qc0 Qe0 SiteTracker.
Import QpI QbK1 QWF Quu Qr8 Q0l QSw QaD QaT Qb3 QeI Qat Qa9 Qmv Qb1Z QaM Qf0 QcH Q9z QbJf QAw QaC.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB Qdg QHK QyN QaMx QQ Qdx QaR QkY QfA Qau QfO Qht Qac Qah QZJ Qb12 QhA QJ QaQ QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import QaZ Qap QG Qlc QcK QaU QY Qad Q9s.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN Qgk QaH QJ QY Qa3 QaP Qab QU.
Import Qap Qac FrameIterationWork QaC Qaj.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qf0 QaM Qr7.
Import Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbX Qqb.
Import QkY QfA Qht Qa7 QaZ QgI.
Import QYL QSw QKD QVk Qmv QaR QaC Qaj QiF Qef Qnj Qha QgV Qkb QiP Q7E QkM Qap.
Import QdO QY Qaz Qas Qab QU Qac QaQ Qr5 Qbe QcH Q6A Qb3D.
Import QQf Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 QeI Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap Qau Qa7 QaC QN QT QnC QaZ QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QV0.
Import Qmv Qjy Qr8.
Import QEx.
Import QR7 Qvr.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu QkM.
Import QfF Qg2 Qil QiK Qar5.
Import QjF QBh Qj5 QaU QaX QbY QfS Qa9 QcH Qa2 Qpy QaZ QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QtK QmZ Qap.
Import MessageFields QaC.
Import QIY.
Import Qab.
Import Qa7 QbM QSF.
Import QbF Qbp QaD QaT Qat Qau Qb3 Qaz Qhl QR6 Q7E QcDX QeI Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import Q9z SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV QJ QY QN QG Qad QbKm.
Import Qap Q9K QaD Qb3 Qas QaT Qau.
Import QhA.
Import Qdx Qab QQ QG Qac Qby QcG QaR QU QN QT ProtectedGlobal QcK.
Import Qad QtK QEr QEM QJ QY QcDd Q9s Qjy Qaj QaC QaZ Quu Qmv QaU Qr8 QxM Q9N QcEE QcE8 QcEc.
Open Scope N_scope.
  Lemma Yhjm {F} key sh f args q(s t:state 64 F)body ls rt val u:evaluate(DecCall key sh f args q,s)=(None,t) ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->QJ.child_run(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Proof.
intros E Enter B;pose proof Enter as(vs&A&L&Tick).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A,L in E.
destruct(clock s=?0)eqn:T0 in E;[apply N.eqb_eq in T0;contradiction|].
rewrite fix_clock_evaluate in E;rewrite B in E.
destruct(_&&_)%bool eqn:Sh in E;[|discriminate E].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
exact(QJ.continuation_run key sh f args q s body ls rt val u Enter B S T).
Qed.
Theorem Yhjn {ExtraR:word 64->N->Prop} input ctxt s0 k(head s t depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib key0:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YFl s ->reached QG.entry_call start Yev st ->reached Yev st YFl s ->reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth YFl s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached YFl s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child)) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+64<=w2n written ->Ya s(strlit "authority")(n2w 0) ->evaluate(YFl,s)=(None,t) ->lower<=clock t ->Ya t(strlit "authority")key0 ->key0<>n2w 0 ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(Yk7 owns key0) /\ w2n key0+20<=dimword 64/\(forall a,YcI key0 20 a ->YD key0 24 a).
Proof.
intros D start Rsel Visit Rtail AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Run Time Chosen Nz watch J Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Rsel)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>J u/\Y7 u bs tx msg fence first(Yk7 owns key0)).
assert(Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(@Yhit _ ExtraR head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
destruct selection_ast as(A&B&C&Dd&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(YflK _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(YflK _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YFl s Yng s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YHU _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(Yhn _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:QJ.entry_call s(strlit "recover_authority")[Yt4]Ylz ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Tail0.
unfold Ya in Chosen;rewrite Yejn in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(YflK _ _ _ _ Tail Diff2)as(Edge3&Sequence).
destruct(YNv _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(YeO kk(YTm,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(YHU _ _ _ _ _ check _ Checked)as Tick2.
destruct(Yhn _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&Args2&Look2&RunV&Accept& ->).
rewrite Yejn in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YflK _ _ _ _ Accept Diff3)as(_&Assign).
pose proof Assign as Assign0.
destruct(Ya3u _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
  pose proof(Y8 _ _ _ _ Path)as R0.
pose proof(reached_child _ _ _ _ _ _ R0(Yhjm _ _ _ _ _ s _ Ylz ls One _ z Capture0 Enr Recover))as R1.
pose proof(reached_child _ _ _ _ _ _ R1 ltac:(rewrite Dd;exact(Ys6 _ _ _ _ Edge3)))as R2.
pose proof(reached_child _ _ _ _ _ _ R2(QJ.seq_right_run _ _ _ _ Warm))as R3.
assert(Env:QJ.entry_call check(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")]fn ll shape)by(exists vv;auto).
pose proof(Ybz _ s Y9B check _ _ fn ll shape R3 ltac:(rewrite E;split;reflexivity)Env)as Rv.
  destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhj1 input ctxt s0 k head s z zw child(ValWord key0)bw lsw rtw(Some(panSem.Return vw))Ylz ls One written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF D(reached_trans _ _ _ _ _ _ Rsel R0)(reached_trans _ _ _ _ _ _ Rtail R0)RoomW Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj1(proj2(Keys p0 u0 R))))Fr BsO TxO Own Pre BsA ArrF BsW Ord Enr Recover ltac:(intros Ez;injection Ez as Ez;exact(Nz Ez)) (EvAll _ _ R1)Enw Bodyw I Js)as(key&Ek&Jw&KRw&Words).
injection Ek as<-.
assert(Mw:mapped zw)by exact(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _ R2(QJ.seq_left_run _ _ _)))).
pose proof(Same zw check Mw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as Qc.
  pose proof(path_mapped _ _ _ _ Ms R3)as Mc.
pose proof Look2 as L2.
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(YdG check(strlit "validate_authorization_checks")_ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mc)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
cbn[eval lookup_kvar]in Va;rewrite Keep,Rec in Va;injection Va as<-.
set(env:=set_locals ll(dec_clock check))in*.
pose proof(Same check env Mc eq_refl eq_refl eq_refl Qc)as Qv.
pose proof Qc as(_&KRc).
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key0 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb).
assert(Fit:w2n key0+20<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
assert(QK:forall x,YcI key0 20 x ->exists b len,(fun b0 len0=>b0=key0/\len0=24)b len/\YD b len x)by(intros x W0;exists key0,24;split;[split;reflexivity|exact(Words x W0)]).
pose proof(reached_trans _ _ _ _ _ _ Rtail Rv)as RtV.
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtail))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(SkAll:forall p0 u0,reached(Yh guestFn_validate_authorization_checks)env p0 u0 ->FLOOKUP(globals u0)(strlit "sk_buf")=Some(ValWord(YE bs))).
{ intros p0 u0 R;pose proof(reached_trans _ _ _ _ _ _ RtV R)as Ru.
exact(YhiD input ctxt s0 k st p0 u0 bs D Visit Ru(proj1(Keys _ _ Ru))). }
pose proof(YaP _ _ _ _ Rv)as Clock;rewrite Run0,RunV in Clock;cbn[snd]in Clock.
destruct(Yhjj input ctxt s0 k head env y depth after(Some(panSem.Return ok))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key0/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key0 lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD Rv)RtV U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH Ka Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW SkAll RunV I ltac:(lia)Qv)as(Jy&KRy).
  pose proof(YI _ _ _ _ RunV(path_mapped _ _ _ _ Ms Rv))as My.
pose proof(Same y last My eq_refl eq_refl eq_refl(conj Jy KRy))as Ql.
assert(Ml:mapped last)by exact My.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm&_&Bfm&_).
pose proof(Same last fin Ml Df Dfm Bfm Ql)as Qf.
pose proof(YI _ _ _ _ Assign0 Ml)as Mf.
pose proof(Same fin(YcX check fin(strlit "ok"))Mf eq_refl eq_refl eq_refl Qf)as Qe.
destruct(Same(YcX check fin(strlit "ok"))(YcX s(YcX check fin(strlit "ok"))(strlit "rec"))Mf eq_refl eq_refl eq_refl Qe)as(Jt&KRt).
exact(conj Jt(conj KRt(conj Fit Words))).
Qed.
End QcEf.
Module QcEg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas QfA Qgk Qby Qae Qaa QaM Qab QJ QG QQ QT QaH QfF ProtectedGlobal.
Import QhA QaG QS7 QRj Qw3 QZJ Qap QyN Qmv QKD QHK QbI QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qaa Qa9 Qap.
Import panSem.
Import QKD Qat Qa9 Qmv Qae QQ QJ Q8O QT.
Import extra.
Import QT QQ Qab QJ Qat Qjy Qae Qaa Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QbI QaQ Qap.
Import Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef QbI.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker.
Import Qab QaR QEH QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT Qawt.
Import QfO Qb4T Qht QdO Qawp Qb52 Qat Qa9 Qae QJ Qab QQ QG QT QaQ Qb53.
Import QaR Qb54 QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l QSw.
Import QaG QZJ QfO QkY QfA QcK Qb12 Qb3z QkM QaM.
Import ProtectedGlobal.
Import QRj Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qa9 QbJX Qab Qw3 QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker Qae Qaa.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qdx QpI QbKB QEM QbI.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qb7l Qlc QVk QKD Qdc Qas.
Import QjN QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l QSw Qat QaT Qa9 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH QG.
Import QbI QiB QHK QyN QaMx QRj QQ Qdx QaR QkY QfA QfO Qht Qae Qaa QZJ Qw3 QcK Qb12 QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import Qap.
Import QxM Q9N QcE8 QcE7.
Open Scope N_scope.
  Theorem Yhjo {F}{ExtraR:word 64->N->Prop}(head x t:state 64 F)(child:word 64)f args body ls rt r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped x ->YF x child ->YH child ->owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->owns(n2w 88)(w2n bs+80-88) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J(set_locals ls(dec_clock x)) ->Y7(set_locals ls(dec_clock x))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Active Fr Own Order Pre Fee Enter Run watch J Js KR.
pose proof Js as((_&Gr&_&_) &_).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&L1&L2&L3&L4&L5&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(child+n2w i)%w) ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Away;exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 M)(YUW x _ _ _ _ _ child a(proj1 M)Active Away Fee Enter) (_,_)(reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a<w2n hp ->memory t a=memory(set_locals ls(dec_clock x))a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory(set_locals ls(dec_clock x))(child+n2w j)%w).
{ intros j Jj;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite !Yq in Eq by(destruct Jj as[->|[->| ->]];try destruct I as[<-|[<-|[<-|[<-|[]]]]];change(dimword 64)with 18446744073709551616;lia).
destruct Jj as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[]]]]];lia. }
refine(Yhis head(set_locals ls(dec_clock x))t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR M Pre Order _ _ D B Cw KR Js).
- intros h H;pose proof(YwQ _ h hp H Ptr)as E;subst h.
exists hp;split;[exact Top|split;[exact A|split;[lia|split;[exact Cap|exact Low]]]].
- intros key InK;exact(G key(or_intror InK)).
Qed.
End QcEg.
Module QcEh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QQ QJ QT QcK QyN.
Import SourceSemantics Parameters.
Import QKD QfO Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Import Q7E QcDH Qbe Qas Qap.
Import list.
Import pan_commonProps.
Import alignment.
Import Qat QfS Qae QaT Qa9 QQ QT QJ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QiN QQ Qab Qae Qad QaR QlO QCf QfO Qht.
Import QKD SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import QVk QaT QWs.
Import extra.
Import ffi.
Import QT QJ Qqb.
Import panSem.
Import QKD Qat Qa9 Qmv Qad Qae QQ QJ Q8O QT.
Import lemmas.
Import Qae Qad QQ Qab Qat Qjy.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QhI QbY Qab Qat QfS Qa9 Qae Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qye Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qdc Qh5.
Import QlO.
Import Q0l.
Import QkY QgI.
Import QYL.
Import QKD QVk.
Import QiF Qef Qnj QgV Qkb QiP.
Import Q7E.
Import Qa2 Qpy.
Import ProtectedGlobal.
Import QMs QKr Qhl QhA Q8O QcDi Qa7 QmZ Qha.
Import Qas5.
Import Qatg QdO QCf Qat QaT Qa9 QaR QT QJ QQ Qab Qb12 QaQ Qad Qae Qmv Qb1Z QaM QyN Qbe Qr7 Qap.
Import SiteTracker.
Import QfO Qht QbNL QWs QxM Q9N QcDy.
Open Scope N_scope.
  Theorem Yhjp {F}{ExtraR:word 64->N->Prop}(hw s mid:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(hp:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->Yn s hp ->Yn mid(Yac hp(n2w 24)) ->w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy ->Yeh s mid(w2n hp)23 ->(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) ->registered_scan_tables mid bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA mid msg ->memaddrs mid=memaddrs s ->be mid=be s ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J mid/\Y7 mid bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord Fr H Top Size Cells Names Live D Bm watch Outside J(((Layout& (Sc&Ix) &Pair&Words) &Ps&StS&RdS) &KR).
pose proof(Yv7 s written second hp Pair H)as Floor.
assert(Al:aligned 3(Yac hp(n2w 24))=true)by exact(YmB _ _).
split.
2:{ destruct(YBr s bs tx msg fence first hp _ KR H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 mid(Yac hp(n2w 24))Top Al ltac:(lia)(Names(strlit "bs")ltac:(discriminate))(Names(strlit "ts")ltac:(discriminate))D Bm).
intros a C;destruct(Y0k s bs tx msg fence first hp _ old fresh warm KR(or_introl Pre)H G a C)as(_&Hi).
exact(Cells a(or_introl Hi)). }
split;[split;[|split;[exact Live|split]]|].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s mid hp _ _ Layout Ix Ms H Top Al ltac:(lia)_ D Bm _).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Ywj s mid written second hp _ Pair H Top Al ltac:(lia)D Bm);[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<-(Words a W);apply Cells;destruct(Outside a W);[left|right];lia.
- pose proof(proj1 Sc)as(hS&_&_&_&HS&_&_&L1S&L2S&L3S&L4S&L5S&_).
pose proof(eq_trans(eq_sym HS)H)as EhS;injection EhS as EhS;subst hS.
split;[|split;[apply(YFx s mid tx fence StS D(Names(strlit "ts")ltac:(discriminate)));intros cS LoS HiS;apply Cells;left;lia|apply(YHz s mid tx hp _ RdS H Top ltac:(lia)D Bm ltac:(lia));intros ax Ha;apply Cells;left;exact Ha]].
apply(Yhhh s mid _ _ _ _ _ _ _ _ _ _ _ _ _ hp(Yac hp(n2w 24))Ps);[|exact H|exact Top|exact Al|lia|exact Fr].
split;[intros k I;apply Names;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate|split;[exact D|split;[exact Bm|split;[exists hp,(Yac hp(n2w 24));split;[exact H|split;[exact Top|lia]]|]]]].
intros c[Lo|Hi];apply Cells;[left;exact Lo|right;lia].
Qed.
End QcEh.
Module QcEi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY QT QaU Qbo QaV QcK Qbk QyN.
Import SourceSemantics Parameters.
Import QKD QbJb QfO Qht Qmv Qad Qbk.
Import QpI SiteTracker QVk.
Import Q7E QbJZ Qbe Qas Qap QcDJ.
Import list.
Import pan_commonProps.
Import alignment.
Import Qat QfS QaT Qa9 QY QQ QT QJ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QiN QQ Qac Qab Qad QaR QlO QCf QfO Qht.
Import QKD Qaq SiteTracker QaV QG ProtectedGlobal Qmv QJ Qa9 Qat.
Import QVk QaT.
Import extra.
Import ffi.
Import QT QY QJ Qqb.
Import panSem.
Import QKD Qat Qa9 Qmv Qad QQ QJ QaV Q8O QT.
Import lemmas.
Import Qad QQ Qaj Qab Qat Qjy QaU.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import QaT QG Qac Qaj QhI QbY Qab Qat QfS Qa9 Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qaq Qbk Qac.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QaU QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qda Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import QEH.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1N Qb1M Qb1c Qdc Qh5 Qawt.
Import Qb4T Qawp Qb52 Qb53.
Import Qb54 QlO.
Import Q0l.
Import QkY QfA QgI.
Import QYL.
Import QSw QKD QVk.
Import QiF Qef Qnj QgV Qkb QiP.
Import Q7E QkM.
Import Qa2 Qpy.
Import ProtectedGlobal.
Import QMs QKr Qhl QhA Q8O QcDi Qa7 QmZ Qha.
Import Qas5.
Import Qatg Quw Qaj QdO QCf Qat QaT Qa9 QaR Qbo QaV Qb12 QaQ Qb1Z QyN Qbk Qbe Qr7 Qap.
Import QfO Qht.
Import QsI Qe0 SiteTracker QJ.
Import QaM Qaq QpI Qmv QT QQ Qac Qab QG Qlc QcK QY Qad QcDJ QbK1 QbJb QbJZ QaU QcDq QxM Q9N QcEh QcE8.
Open Scope N_scope.
  Theorem Yhjq {F}{ExtraR:word 64->N->Prop}(head start hs:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)lower:mapped start ->reached QG.entry_call start Yjr hs ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->YH child ->owns fence(w2n first-w2n fence) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in let Q:=fun u0:state 64 F=>J u0/\Y7 u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr hs q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t) ->forall q s o t,Ybpf q=true ->lreach Yjr hs q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Q s ->Q t.
Proof.
intros M Rv Pre Ord Fr Own watch Outside J Q Writer q s o t Mark Lex Run Good Cut Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhit head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(Yfjn start s q(proj1 M)(reached_trans _ _ _ _ _ _ Rv Visit)Mark)as ->.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rv Visit))as Ms.
pose proof Qs as(((_&Scan&_&_) &_) &_).
destruct(Yfji s t o bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns Ms Scan Own Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Y8 _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
pose proof(reached_byte_order _ _ _ _ PubReached)as Bm.
pose proof(Yhjp head s mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp Ms Pre Ord Fr H Top Size Cells Names Live D Bm Outside Qs)as Qm.
assert(At:lreach Yjr hs YXC mid)by exact(Yqu _ _ _ _ _ _ Lex Site).
assert(Qf:Q fin).
{ refine(YEx YXC mid Q(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))Mm Same0 _ _ publish_code_set_code_only o fin Qm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
apply bool_decide_spec in Write;subst f.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Yqu _ _ _ _ _ _ Site V)as Inner.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Inner)Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite Run,Body in Later;cbn[snd]in Later.
exact(Writer p(strlit "set_code")args x body loc sh z final set_code_writer_nowarm Caller Here En Body Out ltac:(lia) (Same0 x(set_locals loc(dec_clock x))(path_mapped _ _ _ _ Mm(Y8 _ _ _ _ V))eq_refl eq_refl eq_refl P)). }
exact(Same0 fin t(YI _ _ _ _ Pub Mm)(f_equal(fun z=>(memory z,globals z))End)(f_equal memaddrs End)(f_equal be End)Qf).
Qed.
End QcEi.
Module QcEj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QJ QG QQ QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan Qaz QS7 QZJ Qb3 Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaz Qai.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QhI Qan QbY Qab Qaz Qat QfS.
Import Qby Qb3 QaD Qa9 QcH Qaq Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QQ QJ QaV Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qr8 Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker QeS Qke.
Import Qef.
Import Classical.
Import QJ Qaq QU Qad QbX Qkm Qe0 QeS Qqb.
Import Qan Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ Qad QY Qab QQ QG QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qaz Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef Qr8.
Import QT QJ Qaq QY Qad Qac SiteTracker Qca QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf QeS Qdc QG Qan Qah Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk QKD Qaz Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E QsI Qe0 QeS QpI QbK1 Qmv QcH QcK Qr8 Q0l QaD Qau QaR Qat QaT Qa9 Qb3 Qca QH5 Q8O.
Import SiteTracker.
Import Qagw.
Import Qbe.
Import QgM Qwt.
Import QbKk QiZ Qgk.
Import QaCs QbX Qdc Qa6.
Import Qan QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qac Qdx Qap Qdg QHK QyN.
Import QhA QhI QaM QiB QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV Qaq QJ QY QaV QG Qad QbKm.
Import Qqb.
Import QgI.
Import QYL Qhl QKD QVk Qmv QiF Qef Qnj Qai Qha QgV Qkb QiP QcH Qa9 Qat Q7E.
Import Q9K Qb3 Qas QaT.
Import QkY Qau QfO Qht Qah QZJ Qb12.
Import QhA QcG QaR QcDa QyN QpI QG Qlc QcK QbK1.
Import QT QU Qap QeG QaH FrameIterationWork QJ Qab.
Import QaD Qby QQ ProtectedGlobal QY.
Import Qaq Qac.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx QcDZ.
Import list rich_list.
Import Qk2 QEr QeS QcDa QcDZ Qr8 Qaj QbX QdO QY Qaz Qas Qab QU Qac QaQ Qr5 Qbe QcH Qb3D.
Import Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qaq Qad Qau QT Qa6 Qc1 QJ QG.
Import Ast HostMemory.
Import Qa2 Qpy QY Qah.
Import QMs QKr Qaq Qb3 Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 Qan Qc1.
Import Qby.
Import QG QaM QbF.
Import ProtectedGlobal Qdg QaH Qaj.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap Qau Qa7 QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD QV0.
Import Qg2 Qmv Qjy Qr8 Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp Qai.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qaeg Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Qgk.
Import Qcs Qef.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qaeg Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx Qdg QjF QBh Qj5 Qdc.
Import ProtectedGlobal Qa6.
Import Qaj QaX Qac QhI QbY QfS Qa9 QcH Qc1 Qa2 Qpy QMs.
Import Qaq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QY QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qah QG Qa7 Qan Qai QT QaM QbM QQ QSF QJ.
Import QbF Qbp Qad QaD QaT Qat Qau Qb3 Qaz Qhl QR6 Qbe Q7E QaV Q8O QcDd QcDn QxM Q9N QcEU QcEb.
Open Scope N_scope.
  Theorem Yhjr {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth Yjr hs ->reached Yev st Yjr hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in forall q f xs u b ls rt o t,(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->lreach Yjr hs q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord watch J q f xs u b ls rt o t Which Path Here Enter call Ev Fin Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ Path)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(YjI _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Ygi f _ _ _ _ xs Path Here)as InA.
pose proof(Ybz _ hs q u f xs b ls rt Ru Here Enter)as Inside.
destruct valid_body_getter_args as(A1&A2);destruct getter_lookups as(L1&L2).
destruct Which as[->| ->].
- rewrite A1 in InA;destruct InA as[<-|[]].
destruct(YdG u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(Yhjh(Yh guestFn_account_exists)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_intror eq_refl)))account_exists_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
- rewrite A2 in InA;destruct InA as[<-|[]].
destruct(YdG u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
exact(Yhjh(Yh guestFn_get_pre_state_account)input ctxt s0 k head call t depth after o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(or_intror(or_intror(or_introl eq_refl)))getter_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Fin Time Live).
Qed.
Theorem Yhjs {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->reached Yev st Yjr hs -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n written ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in forall q xs u b ls rt o t,lreach Yjr hs q u ->YJ q(strlit "get_code")xs ->QJ.entry_call u(strlit "get_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord watch J q xs u b ls rt o t Path Here Enter call Ev Fin Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ hs q u _ xs b ls rt(Y8 _ _ _ _ Path)Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Rsth Inside)as Rt.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Visit Rt))as Mc.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit Rsth)(Y8 _ _ _ _ Path))))Enter)as Id;change(b=Yh guestFn_get_code)in Id;subst b.
pose proof(YhiD input ctxt s0 k st _ call bs D Visit Rt(KeysB _ _ Rt))as Buf.
exact(Yhja head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR o Mc Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord Buf Ev Fin Live).
Qed.
End QcEj.
Module QcEk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QaU QJ QG QT QaH QfF QU Qai ProtectedGlobal.
Import QhA Qan QS7 QZJ Qb3 Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import QaU Qai.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QY QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU Qaj QhI Qan QbY Qab Qat QfS.
Import Qby Qb3 QaD Qa9 QcH Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QJ Q8O QT.
Import extra.
Import QT Qad Qaj Qab QJ Qat Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qad QY.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QaU QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QaD Qb3 QaR Qa6.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qat Qa9 Qau QJ Qad QY Qab QG QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ QY Qad SiteTracker QU.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc QG Qan Qdx QpI Qaj QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy QVk QKD Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E QsI Qe0 QpI Qmv QcH QcK Q0l QaD Qau QaR Qat QaT Qa9 Qb3 QH5 Q8O.
Import SiteTracker.
Import Qagw.
Import Qbe.
Import QgM Qwt.
Import QbKk QiZ Qgk.
Import QaCs QbX Qdc Qa6.
Import Qan QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qaj Qab QaH.
Import Qdx Qap Qdg QHK QyN.
Import QhA QhI QaM QiB QT QU Qlc QaMx QaQ QZJ Qc1 Qai QarB QgV QJ QY QG Qad QbKm.
Import Qqb.
Import Qa7 Qbe QgI.
Import QYL Qhl QKD QVk Qmv QiF Qef Qnj Qai Qha Qkb QiP QcH Qa9 Qat Q7E.
Import Q9K QaD Qb3 Qas QaT QaQ.
Import QkY Qau QfO Qht QZJ Qb12.
Import Qap.
Import QhA.
Import Qdx Qaj Qab QY QG Qby QcG QaR QU QT Qad ProtectedGlobal QcK.
Import QJ QgV QcDb QaU QcDa QxM Q9N QcEb.
Open Scope N_scope.
  Theorem Yhjt {ExtraR:word 64->N->Prop}(R0:prog 64)input ctxt s0 k(head e0 fin0 en t depth after:state 64 HostMemory.HostMemory)r0(v:panSem.v 64)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth R0 e0 ->reached Yev st R0 e0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->evaluate(R0,e0)=(r0,fin0) ->lower<=clock fin0 ->reached R0 e0(Yh guestFn_get_account)en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J en/\Y7 en bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RD Rst0 U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Run0 Cut At Ev watch J Pen.
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run0,Ev in Clock;cbn[snd]in Clock.
exact(Yhjh(Yh guestFn_get_account)input ctxt s0 k head en t depth after(Some(panSem.Return v))child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RD At)(reached_trans _ _ _ _ _ _ Rst0 At)U P Room Sp0 Keys BsH Addr Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev I ltac:(lia)Pen).
Qed.
End QcEk.
Module QcEl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 QdY Qa9 QbE Qb3 QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv QDU Qas Qaa Qa0 QbE QaT Qb5.
Import Q8w QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2 QsA.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import QfS QiN.
Import QlO QCf.
Import QdO Qa0.
Import QQs SiteTracker.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QcDT QbLf QbLj QdY QcF Qlq QSw Qc7 QcC Qb5 QfO Qas QbE QqA Qht Q0I Qs2 Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl QaT Qb3.
Import QbKt QsA QKD QVk Qmv QaR QT QU QQ Qad QiF Qef QJ Qnj Qha QgV Qae Qkb Qab QiP QcH QZ Qa9 QaJ Qat QaQ Qbh QaD Qkt Qau Q9Y QkM Qap Qaa.
Import QcE1 QcEM QcE4 QcDS Q8w.
Open Scope N_scope.
  Theorem Yhju {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->YenK s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) /\ (exists hp row,Yn t hp/\Yo row=dst/\YaB t hp row).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Strong Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(Yhhv s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Strong Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &_&RCt&FrK).
destruct(YqA s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(Yhik t top0 top Ht0 Ht)as E0;subst top0.
pose proof(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(YfoF s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(Yen s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(Yhik s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
pose proof(YaQ t top mv Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(Yhik s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(Yhik t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yo it2=Yo mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Yba t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|split;[intros h1 h2 Hs1 Ht2;pose proof(Yhik s h1 hp Hs1 H)as Ea;pose proof(Yhik t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1|exists top,mv;exact(conj Ht(conj Am Rm))]].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(Yhik s h hp Hh2 H)as Eh;subst h.
destruct(YhjB s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
End QcEl.
Module QcEm.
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
Import alignment.
Import QcC QcF Qat QbV Qa0 QfS Qae QaT Qa9 QU QQ QT QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QZ QT QU QiN QQ Qab Qae Qa0 QaR QlO QCf.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QcDi.
Import panSem.
Import Qa0 Qat QbV Qby QcDx QT QJ QQ QaT Qae Qab QU QZ QiP QhA.
Import lemmas.
Import Parameters.
Import Qa0 Qa9 Qat QaT QZ.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qhl Qat Qa9 QcG QcF QaT.
Import extra.
Import ffi.
Import Qqb Qmv Q8O QT QQ QJ Qjy QZ QU QhI QbY Qab Qat QfS QbV Qa0 Qa9 Qae Qap QcF.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qa0 QaT Qat QMa QaM QaX QhI QbY QbV Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5.
Import QlO.
Import QdO.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QVk Qmv.
Import QiF Qnj Qha QgV Qkb QiP.
Import Qap Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi QsA QZM QcDx QaR QQ Qab QT QJ Qr5 Qef Qas QhA Qat Qa0 QcF Qae QZ Qa9 QaT QU QaQ QcC Qb3o Q9N Q8w QbV.
Open Scope N_scope.
  Lemma Yhjv {F}(u:state 64 F)tx spec dst:Ydl u tx ->(record_offset spec=16 \/record_offset spec=48) ->Yl u tx(record_offset spec)=Word dst ->YenK u spec dst.
Proof.
intros(hq&Hq&Rd)Off Sl;right.
intros hp row H Ad Rr.
destruct(Rd _ Off)as(r0&S0&R0).
rewrite Sl in S0;injection S0 as Ed.
pose proof(QZM.Yne _ hp hq H Hq)as E;subst hq.
pose proof(Yba u hp hp row r0 Rr(YaQ u hp r0 R0)ltac:(congruence))as E;subst row.
exact R0.
Qed.
  Theorem Yhjw {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yl s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ydl s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) -> (exists hp row,Yn t hp/\Yo row=dst/\YaB t hp row) ->Ydl t tx.
Proof.
intros RT Tin O1648 Slot M T Kk V Run(hq&Hq&Rd)SlotK(top&mv&Ht&Am&Rm).
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QZM.Yne _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YqA _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top2&Ht2&At2&Span)).
pose proof(QZM.Yne _ top2 top Ht2 Ht)as E1;subst top2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(N.eq_dec off(record_offset spec))as[Eo|Ne].
- exists mv;split;[|exact Rm].
rewrite(SlotK off Hoff),Eo,Slot,Am;reflexivity.
- destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(Yhid off Hoff)as(peer&Pin&Eoff).
destruct(List.In_nth_error tx_rows peer Pin)as(j&Nj).
assert(Neq:spec<>peer)by(intros E;subst peer;exact(Ne(eq_sym Eoff))).
assert(Sp:Yl s tx(record_offset peer)=Word(Yo kept))by(rewrite Eoff;exact Sk).
exists kept;split.
+rewrite(SlotK off Hoff);exact Sk.
+apply(Ycm2 t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YenP s t bs tx msg fence first owns false spec dst key value ret peer j kept h1 RT Tin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
End QcEm.
Module QcEn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy QZ QU Qaa Qfu.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 Qb3 Qbv QaD Qae Qaa Qau Qap Qb2 Qg7.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qb2 Qbv Qap QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Qg7 Q7E Qfu Qas Qaa Qa0 QaT.
Import QfO Qht QdO Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO QCf.
Import Qb3.
Import QfO QdO QaT Qa0.
Import SiteTracker ProtectedGlobal.
Import Q0l.
Import QkY Qht Qa7 QaZ Qbe QgI.
Import QYL Qhl QKD QVk Qmv QaR QT QU QQ Qad QiF Qef QJ Qnj Qha QgV Qae Qkb Qab QiP QZ Qat QaQ QaD Qa9 QcH Qau Q7E Qfu Qb2 Qbv Qg7 Q9Y QkM Qap Qaa.
Import Parameters.
Import QxM Qb4Z Q9N QcEN QcE7 QcEP QcEl QcEm.
Open Scope N_scope.
  Theorem Yhjx {F}{Ex:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->(record_offset spec=16 \/record_offset spec=48) ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ex/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin O1648 Slot Fit QK T Kk V Run watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
assert(Mut:~List.In(record_offset spec)[8;24;40;56])by(destruct O1648 as[E|E];rewrite E;intros I;cbn in I;destruct I as[E2|[E2|[E2|[E2|[]]]]];discriminate E2).
assert(Off64:record_offset spec<=64)by(destruct O1648 as[E|E];rewrite E;lia).
pose proof(Yhjv s tx spec dst RdS O1648 Slot)as Strong.
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E;exact(eq_sym E)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YwQ s x y Hx Hy);lia).
pose proof(YhjH s s bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(YrV s bs tx msg fence first _ _ KR RMs)as KR2.
assert(Inc:forall b len,owns b len \/(Kx b len \/mtrR b len) ->(owns b len \/Kx b len) \/mtrR b len)by(intros b len O;tauto).
pose proof(Yen s bs tx msg fence first _ _ Inc KR2)as KR3.
assert(QK2:forall x,YcI key(record_key_size spec)x ->exists b len,(Kx b len \/mtrR b len) /\YD b len x).
{ intros x W0;destruct(QK x W0)as(b&len&Kb&C);exists b,len;split;[left;exact Kb|exact C]. }
destruct(Yhju s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/mtrR b len)spec dst key value ret M Lay Ix KR3 Sub Tin Mut Off64 Strong Slot Fit QK2 T Kk V Run)as(Lt& (Sct&Ixt) &RTt&Frm&High&WarmK&Mono&Exp).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof(w2n_lt h1)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
rewrite HLm,Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply(Frm fence(w2n first-w2n fence)_(or_introl Fo));unfold YD;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
split.
- split.
+split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact(YhjG t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Lt)|]]].
intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
*exact(Cw 112(or_introl eq_refl)).
*exact(Cw 168(or_intror(or_introl eq_refl))).
*exact(Cw 176(or_intror(or_intror eq_refl))).
*exact(Mw 152(or_introl eq_refl)).
*exact(Mw 160(or_intror eq_refl)).
+split;[|split;[refine(Yeq0 s t bs tx msg fence first owns false spec dst key value ret RTs Tin _ Slot M T Kk V Run StS _)|refine(Yhjw s t bs tx msg fence first owns spec dst key value ret RTs Tin O1648 Slot M T Kk V Run RdS _ Exp)]].
2:{ cbn;destruct O1648 as[E|E];rewrite E;discriminate. }
2:{ unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YD;rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
2:{ intros off Hoff;unfold Yl;apply(Frm tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto)));unfold YD;destruct Hoff as[-> | ->];rewrite Yq by(pose proof(w2n_lt fence);change(dimword 64)with 18446744073709551616 in*;lia);lia. }
pose proof(Yen t bs tx msg fence first _ mtrR(fun b len O=>or_intror(or_intror O))RTt)as RTm.
pose proof(YhjH s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
pose proof RM as(hR&oR&fR&wR&HR&_&_&_&_&_&_&_&_&_&_&_&WlR&GR&_&_).
assert(WL:forall off,(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhjC s msg wR WlR off r0 Off S0)as(w&Iw&Aw).
pose proof(proj1(proj1 GR w(in_or_app _ _ _(or_intror Iw))))as Rw.
assert(Sw:Yl s msg off=Word(Yo w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6r s msg off hR w Lw Sw Rw))as Tw.
exists hR,w;split.
- unfold Yl in*;rewrite(Mw off Off);exact Sw.
- exact(Yfc s t hR w Tw Dm Bm(fun b len cell Seg C=>WarmK hR w off HR Rw Off Sw b len cell Seg C)). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
- exact(Yen t bs tx msg fence first _ _(fun b len O=>match O with or_introl A=>or_introl A|or_intror B=>or_intror(or_introl B)end)RTt).
Qed.
End QcEn.
Module QcEo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdY Qat QbV Qa9 Qau Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qat Qau Qjy Qbm.
Import alignment.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QhI QbY Qab Qat QfS QbV Qa0 QdY Qa9 Qbi QaD QaJ Qae Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QeH QeB QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QbV QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QQ Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae QeR Qwr.
Import Qau QaJ Qby Qbh QaD Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv QeR Qas QbV Qa0 Qbi QaT Qbm Qb5.
Import Qht QeB QdO Qat Qa9 Qbh Qau Qae QJ Qad Qab QQ QT QaQ.
Import QaJ QaD QcC QTp QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QiN.
Import QlO.
Import QMF.
Import SiteTracker ProtectedGlobal Qmv.
Import Q0l.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf QTp Qht QeB QbLH QcC QQf QcF.
Import QbNJ QeH Qbe QaD Qbm Qbi QaJ QeR Qbh QT QJ QQ Qae Qad Qab QiP QhA QaX Qa0 Qau Qa9 QaT Qat QVk QdY QbV QcDm QcE7.
Open Scope N_scope.
  Lemma Yhjy {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X hp kb(sz:N):YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YhiS X hp kb sz) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yfur X 0 hp b len(proj1(DirCover b len P))).
exact(proj1(proj2(Yon t h0 dir parts records zones Dir b len P))).
Qed.
Lemma Yhjz {F}(t:state 64 F)bs tx msg owns X hp kb(sz:N):Yj7 t bs tx msg owns(YhiS X hp kb sz) ->Yj7 t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& ((_&_& [Xb|(-> &p&k&Xp&Cp)]) &_) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YD in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
Lemma Yhk0 {F}(t:state 64 F)top X hp kb(sz:N):YfpC t top(YhiS X hp kb sz) ->YfpC t top X.
Proof.
intros C ix N R b len S;apply(Yfur X 0 hp b len(proj1(C ix N R b len S))).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcE t top _ _ _ _ Ri Bi Si b len S))).
Qed.
Theorem Yhk1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top kb:word 64)(sz:N)(owns X:word 64->N->Prop):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X ->YfpC s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\ Yj7 t bs tx msg owns X/\YfpC t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->w2n kb+sz<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YwQ s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Yba s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(YtX s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=YhiS X hp kb sz).
assert(RCY:YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YwQ s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;pose proof(Ywb s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P).
split;[split;[apply N.le_0_l|split;[|left;exact(DirCover b len P)]]|right;lia].
exact(proj2(proj2(Yon s hp dir parts records zones Dir b len P))). }
assert(CovY:Yj7 s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YwQ s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(Ha&Hole).
exists a,8;split;[split;[split;[apply N.le_0_l|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|destruct Hole;[left;lia|right;lia]]|].
unfold YD;lia. }
assert(IxY:YfpC s hp Y).
{ intros ix Nm R b len S;pose proof(IxL ix Nm R b len S)as Lb.
split;[split;[apply N.le_0_l|split;[|left;exact(IxCov ix Nm R b len S)]]|right;exact Lb].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcE s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YD b len a ->memory t a=memory s a).
{ intros b len a((_&Hb&_) &Hole)Ca;unfold YD in Ca;apply Band;[lia|destruct Hole;[left;lia|right;lia]]. }
destruct(YfpD s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yhjy t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp kb sz RCt)|split;[exact Ixt|split]].
- exact(Yhjz t bs tx msg owns X hp kb sz Covt).
- exact(Yhk0 t top X hp kb sz IxCt).
Qed.
Theorem Yhk2 {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top kb:word 64)(sz:N):Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s Ex ->YbA s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a)) ->w2n kb+sz<=floor ->w2n kb+sz<=w2n arr+128 ->w2n kb+sz<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a) ->memory t a=memory s a) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t Ex/\ YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YwQ s h hp H0 H)as E;subst h.
destruct(Yhk1 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top kb sz owns X M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YyO s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydw s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yo r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YD in C;apply Band;[lia|right;lia].
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QcEo.
Module QcEp.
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
Import alignment.
Import Qat Qbi Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qbh QaR QaE QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import QaD QZ QT Qaa QaE QiN QQ Qab QaJ Qau Qae Qad Qbh Qbi Qbm Qa0 QaR QlO QCf QfO QWs QeR Qlq Qht.
Import QKD SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QaT QWs.
Import extra.
Import ffi.
Import QT QJ Qqb.
Import panSem.
Import QKD Qat Qa9 Qau Qmv Qad Qae QZ QQ QJ Q8O QT.
Import lemmas.
Import Qae Qad QQ Qab Qat Qau Qjy QZ Qfu Qbm Qaa.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT QZ QhI QbY Qab Qat QfS QaE Qa0 Qa9 Qbv Qbi QaD QaJ Qae Qaa Qbh Qau Qap Qb2 Qg7.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr QaE.
Import Qby.
Import QCB Qb1K Qb1M Qb1Z Qdc Qh5 Qb5.
Import QlO.
Import QfO QWs.
Import Q0l.
Import QkY QgI.
Import QYL.
Import Qlq Qmv.
Import QiF Qef Qnj QgV Qkb.
Import Q7E Q9Y QkM.
Import Qap Qa2 Qpy QaZ Qbv.
Import Qb2 ProtectedGlobal.
Import QMs QaM QKr Qhl Q8O QcDi Qg7 Qfu Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht.
Import Qbe QaD Qbm Qbi QaJ QeR Qbh QaR QT QJ QQ Qae Qad Qab Qaa QZ QiP QhA QaX Qa0 Qau Qa9 QaT Qat QVk QKD.
Import QAi QQt QRa QcG QbKo Qgk Qby QfF QS7.
Import Qb5 Qb3z Qbe QkM.
Import QWs QnC Qb1Z QbJX.
Import QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 QFt Qkm QJf QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD QaE Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E Qg7.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l QaJ QaD Qat Qa0 QaT Qa9 Qbh Qb2 Qbv Qlq QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht Qad Qae Qbi Qaa QZJ QcK Qb12 QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import QaZ Qap QZ QiN QcDi QxM Q9N QcEe QcEo QcEN QcEP QcE7.
Open Scope N_scope.
  Lemma Yhk3 {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)(sz:N)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb sz ->w2n bs+80<=w2n kb ->w2n kb+sz<=w2n tx ->Yn s hp ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+sz<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YwQ s h hp Ptr H)as E;subst h.
unfold Yi1 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcE s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
Theorem Yhk4 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(jl next cnt:word 64):mapped s ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->globals t=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true -> (forall hp,Yn s hp ->w2n hp<=w2n next/\w2n next<=w2n Yy/\YUo s t hp next jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm Al Grow watch J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Alh&Cap&Grp).
destruct(Grow hp H)as(Lo1&Hi1&Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Ht:Yn t next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n jl \/w2n jl+YP<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n Yy)by lia.
assert(Read:forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s h owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros h old fresh warm Hh Bl Tl Wl G0 a C;pose proof(YwQ _ h hp Hh H)as Eh;subst h.
destruct(Yhk3 s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)as(Hi&Hole).
exact(Band a Hi Hole). }
destruct(Yhk2 s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp next jl YP Lay Ix Ms H Ht Al Span(fun old fresh warm _ _ _ G0 a C=>Yhk3 s bs tx msg fence first hp jl YP owns old fresh warm RT OwnLog JLo JHi H G0 a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
assert(Kc:forall c,watch c ->memory t c=memory s c).
{ intros c Wc.
pose proof Fr as(FLo&FHi&_);change(2952790016<=w2n child)in FLo;change(w2n child+280<=2965299200)in FHi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
destruct Wc as[->|[->|[->|[->| ->]]]].
1-3:apply Write;[right|];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:apply Band;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ exact(YhiN s t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp next KR(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n jl+YP<=w2n a)by(intros ax Wax;lia).
exact(Ywj s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YFx s t tx fence StS Dm TG);intros cS LoS HiS;apply Band;[lia|right;lia]|exact(Yhjl s t bs tx msg fence first owns jl YP hp next RT OwnLog JHi ltac:(lia)RdS H Ht Lo1 Dm Bm Band)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 s bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RT9.
pose proof RT9 as(h9&_&_&_&H9&_&_&_&_&_&_&_&Gbs9&Gts9&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs9 in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts9 in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn s x ->Yn s y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(YwQ s x y Hx Hy);lia).
pose proof(YhjH s s bs tx msg fence first fenceR firstR _ mtrR RT9 RM Mono0)as RMs.
pose proof(YrV s bs tx msg fence first _ _ RT9 RMs)as KR2.
pose proof(YhiN s t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp next KR2(fun b len O=>or_introl O)H Read Ht Al Span BG TG Dm Bm)as KR2t.
pose proof(Yen t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(YwQ s x hp Hx H),(YwQ t y next Hy Ht);exact(proj1 Span). }
pose proof(YhjH s t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YBr s bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydn s hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(YhjC s msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yl s msg off=Word(Yo w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6r s msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yl in*;rewrite(Kc _ Wo);exact Sw.
- apply(Yfc s t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,load_table in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcEp.
Module QcEq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD QdY Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qs2 Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa0 QdY Qa9 QbE Qb3 QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QbE Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY QdY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qy9 QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qy9 Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import Qap QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM QaZ Qh5 Qmv Q7E QDU Qas Qaa Qa0 QbE QaT Qb5.
Import QfO Qht QdO Qat Qa9 Qbh Qau Qae QJ QZ Qad Qab QQ QT QU QaQ Qs2 QsA.
Import QaR QaJ QaD QcC Qb3 QcH Q0I QqA Qlq QlO QcF.
Import pan_commonProps.
Import QfS QiN.
Import QlO QCf.
Import QdO Qa0.
Import QQs SiteTracker.
Import Q0l.
Import QkY Qbe QgI.
Import QYL.
Import QcDT QbLf QbLj QdY QcF Qlq QSw Qb9A Qc7 QcC Qb5 QfO Qas QbE QqA Qht Q0I Qs2 Qa2 Qpy Qa7 QaZ.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl QaT Qb3.
Import QcDl QbKt QsA QKD QVk Qmv QaR QT QU QQ Qad QiF Qef QJ Qnj Qha QgV Qae Qkb Qab QiP QcH QZ Qa9 QaJ Qat QaQ Qbh QaD Qkt Qau Q7E Q9Y QkM Qap Qaa.
Import QcE1 QxM Qb4Z Q9N QcEH QcEN QcEP QcE7.
Open Scope N_scope.
  Theorem Yhk5 {F}{ExtraR:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)spec(dst key value:word 64)ret:mapped s ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ExtraR ->YbA s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->Yf1i s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t ExtraR/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YD b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall h r off,Yn s h ->Ybl s h r ->(off=152 \/off=160) ->Yl s msg off=Word(Yo r) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) /\ (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2).
Proof.
intros M Lay Ix KR Sub Tin Mut Off64 Linked Slot Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yeq s hp(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>Yop owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(YrV s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcI key(record_key_size spec)x ->exists b len,K b len/\YD b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(Yhhw s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
destruct(YhiR s t X bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp spec dst key value ret K BaseK M RCK Tin Mut Linked Slot Fit QKK T Kk V Run)as((top0&mv&Ht0&Am&Rm) &RCt&FrK).
destruct(YqA s t hp ret M H Al Cap Run)as(_& (top&Ht&At&Sp1&Sp2)).
pose proof(YwQ t top0 top Ht0 Ht)as E0;subst top0.
pose proof(YdV s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K _ RCK)as ScK.
pose proof(YfoF s t bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first spec dst key value ret(conj(Yen s bs tx msg fence first K _ BaseK(proj1 ScK))(proj2 ScK))Ix Tin Slot M T Kk V Run)as Ixt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YwQ s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydn s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
destruct(Ybv s tx tx_rows fs spec Tl Tin)as(pre&item&post&FsEq& ((_&SlotI) &_)).
assert(Ai:Yo item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(Ifs:List.In item fs)by(rewrite FsEq;apply in_elt).
assert(It:List.In item((os++fs)++wl))by(apply in_or_app;left;apply in_or_app;right;exact Ifs).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yo item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)item ->YD base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Ylk s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhhx item bq nq Ap)Cc). }
pose proof(proj1 Rm)as Rmv.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Fown:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(Yfpt s t bs tx msg fence first owns X hp os fs wl item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&H0&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YwQ s h0 hp H0 H)as E3;subst h0.
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Txw Tl);intros q I; [exact(proj1(proj1 Group2 q(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 GK q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst fresh.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YEl s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcE s hp _ _ _ _ Rix Bi Si(Yo index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yau(fun c k=>c=Yo index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
pose proof(IxAp c k(Yo index)88(or_intror(or_intror(ex_intro _ item(conj(in_or_app _ _ _(or_intror Ifs))Sg))))(or_introl(conj eq_refl eq_refl)))as Q.
unfold YU in*;lia. }
assert(Hd:YRc s t(Yo index)).
{ intros c Cc;exact(Keep(Yo index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(Yfpu s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yeq t top(Yur YnM written)[auth_row written a0;auth_row second b0]).
{ apply(YyO s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcE s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
pose proof(proj1 RCt)as(h2&os2&fs2&wl2&Ptr2&_&_&_&_&_&_&_&_&_&_&Tl2&_&G2&_&_).
pose proof(YwQ t h2 top Ptr2 Ht)as E4;subst h2.
destruct(Ybv t tx tx_rows fs2 spec Tl2 Tin)as(pre2&it2&post2&FsEq2& ((_&Slot2) &_)).
assert(SlotT:Yl t tx(record_offset spec)=Word dst).
{ pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
unfold Yl in*;rewrite(FrK tx 72 _(OwnsK tx 72 To));[exact Slot|].
unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A2:Yo it2=Yo mv)by(rewrite SlotT in Slot2;injection Slot2 as E5;rewrite Am;exact(eq_sym E5)).
assert(I2:List.In it2((os2++fs2)++wl2))by(apply in_or_app;left;apply in_or_app;right;rewrite FsEq2;apply in_elt).
pose proof(Yba t top top it2 mv(proj1(proj1 G2 it2 I2))Rmv A2)as E6;subst it2.
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yau(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(Yhih s t t hp top X[auth_row written a0;auth_row second b0]mv YnM written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yen t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(Yhhw t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(Yfps t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcE t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yen t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YOh s t hp item key value ret Ri H Cap M Ti Kk V Run).
+split;[|intros h1 h2 Hs1 Ht2;pose proof(YwQ s h1 hp Hs1 H)as Ea;pose proof(YwQ t h2 top Ht2 Ht)as Eb;subst h1 h2;exact Sp1].
intros h r off Hh2 Rr Off Sr b len a Sg C.
pose proof(YwQ s h hp Hh2 H)as Eh;subst h.
destruct(YhjC s msg wl Wl off r Off Sr)as(w&Iw&Aw).
assert(Iw':List.In w((os++fs)++wl))by(apply in_or_app;right;exact Iw).
pose proof(Yba s hp hp w r(proj1(proj1 GK w Iw'))Rr Aw)as Ew;subst w.
assert(Ne:Yo item<>Yo r).
{ intros E;rewrite map_app in ND.
apply(NoDup_app_disj(map Yo(os++fs))(map Yo wl)ND(Yo item)); [apply in_map;apply in_or_app;right;exact Ifs|rewrite E;apply in_map;exact Iw]. }
pose proof(proj2 GK item r It Iw' Ne)as ApR.
destruct Rr as(Br&Wr&Sr2&Rpr).
destruct(YcE s hp _ _ _ _ Rpr Br Sr2 b len Sg)as(L88&L24&Lhp).
apply(Keep b len a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Swi;exact(ApR b len c k Sg Swi).
Qed.
Theorem Yhk6 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop)(bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key value:word 64)ret:mapped s ->YH child ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 ->(record_offset spec<>16/\record_offset spec<>48) ->Yf1i s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M Fr KR Sub Tin Mut Off64 Off32 N1648 Linked Slot Fit QK T Kk V Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exact(YhjI head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key(record_key_size spec)Fr Dm Bm KR Sub QK(fun Kx' KR' QK' Lay Ix=>Yhk5 s t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx' spec dst key value ret M Lay Ix KR' Sub Tin Mut Off64 Linked Slot Fit QK' T Kk V Run) (fun R0 P0 S0=>Yeq0 s t bs tx msg fence first owns false spec dst key value ret R0 Tin Off32 Slot M T Kk V Run S0 P0) (fun R0 P0 S0=>Yhj4 s t bs tx msg fence first owns false spec dst key value ret R0 Tin N1648 Slot M T Kk V Run S0 P0)).
Qed.
End QcEq.
Module QcEr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QZ QQ QJ Q8O QT.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Qat Qau Qjy QZ QU Qaa.
Import alignment.
Import Qaa.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qac Qaj QhI QbY Qab Qat QfS QaE Qa0 Qa9 Qb3 QaD Qae Qaa Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import SiteTracker.
Import QlH.
Import QiN QTA Qaj QjJ QCJ QRY Qwr QaE.
Import Qby.
Import Qap QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv Q7E Qas Qaa Qa0 QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import QfS QaE QiN QlH.
Import QlO.
Import SiteTracker.
Import Q0l.
Import QkY QgI.
Import QYL.
Import Qb9A.
Import QfO Qas Qa2 Qpy QaZ Qac.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Qb3.
Import Qmv.
Import QiF Qef Qnj QgV Qkb Q7E Qap.
Import Q8O QcDi Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg Qaj QdO QCf Qht.
Import Qbe QaD QaR QT QJ QQ Qae Qad Qab QU Qaa QZ QiP QhA QaX Qa0 Qau QcH Qa9 QaT Qat QVk QKD.
Import QAi QQt QRa QbKo Qgk Qby QfF QS7.
Import Qb3z.
Import QnC Qb1Z QbJX.
Import QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 QFt Qkm QJf Qf9 QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QpI Qmv QcH Q0l QaD Qat Qa0 QaT Qa9 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx Qdx QaR QkY Qau QfO Qht QZJ QcK Qb12 QhA.
Import ProtectedGlobal.
Import QaZ Qap QcDi QQ Qaj QT QU QZ QJ QaZp QaM QaX QaE QaQ Qqb Qr7 Qae Qbe.
Import QiN QbX QcG Qac Qab QJs Qb3 Qaa Qad Qb9A QlH QbM2 QxM Q9N QcEn QcE8 QcEp QcEq QcE7.
Open Scope N_scope.
  Theorem Yhk7 {F}{ExtraR:word 64->N->Prop}(root:prog 64)(head start s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)spec(dst key val:word 64)ret(jl:word 64):mapped start ->reached root start(Yh guestFn_jset)s ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord jl) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->record_offset spec<=64 ->record_offset spec<>32 -> (record_offset spec<>16/\record_offset spec<>48 ->Yf1i s dst) ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->(forall x,YcI key(record_key_size spec)x ->exists b len,Kx b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Mst Reach Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG Tin Mut Off64 Off32 Linked Slot Fit QK T K V Run watch J(Js&KR).
pose proof(path_mapped _ _ _ _ Mst Reach)as Ms.
pose proof Js as((_& (Sc&_) &Tb&_) &_).
pose proof Tb as(hp&a0&b0&H&Al&Cap&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
destruct(YEM root start s t hp jl dst key val ret Ms H Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Log CapG T K V Reach Run)as(en&fin&rv&next&cnt&AtH&EvalH&End&_&Ten&Ken&Ven&AlN&Span&_&G&Dm&Bm&Write).
assert(Grow:forall h,Yn s h ->w2n h<=w2n next/\w2n next<=w2n Yy/\YUo s en h next jl).
{ intros h Hh;rewrite(YwQ _ h hp Hh H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
destruct(Yhk4 head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR jl next _ Ms Fr Pre Ord OwnLog JLo JHi JArr ArrF JW G Dm Bm AlN Grow(conj Js KR))as(Jen&KRen).
assert(Ht:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(SlotEn:Yl en tx(record_offset spec)=Word dst).
{ unfold Yl in*;rewrite Write;[exact Slot| |];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ Mst AtH)as Men.
assert(Leaf:J fin/\Y7 fin bs tx msg fence first(fun b len=>owns b len \/Kx b len)).
{ assert(Dec:(record_offset spec=16 \/record_offset spec=48) \/(record_offset spec<>16/\record_offset spec<>48)).
{ destruct(N.eq_dec(record_offset spec)16)as[E|N1];[left;left;exact E|].
destruct(N.eq_dec(record_offset spec)48)as[E|N2];[left;right;exact E|right;exact(conj N1 N2)]. }
destruct Dec as[O1648|N1648].
- exact(Yhjx head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin O1648 SlotEn Fit QK Ten Ken Ven EvalH Jen).
- pose proof(YfrE s en bs tx msg fence first owns hp next spec dst jl RT H Ht(proj1 Span)OwnLog Tin Slot(Linked N1648)Dm Bm(fun a Hi Away=>Write a(or_introl Hi)Away))as LinkedEn.
exact(Yhk6 head en fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR spec dst key val rv Men Fr KRen Sub Tin Mut Off64 Off32 N1648 LinkedEn SlotEn Fit QK Ten Ken Ven EvalH Jen). }
destruct Leaf as(Jf&KRf).
assert(EqX:Yx t=Yx fin)by exact(f_equal(fun x=>(memory x,globals x))End).
exact(Yhit head fin t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(YI _ _ _ _ EvalH Men)Pre Ord EqX(f_equal memaddrs End)(f_equal be End)(conj Jf KRf)).
Qed.
End QcEr.
Module QcEs.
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
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QT QJ QaQ QaR QaE QiN QdO QbE QcG Qac Qab QJX QJs QxM Qb3.
Import panLang.
Import Q7P QFq Q3u Qaj Qby QbM3 QPC Qdv.
Import extra.
Import ffi.
Import QT QJ Qqb.
Import words alignment.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU QQ QJ Q8O QT.
Import lemmas.
Import QQ Qaj Qab Qat Qau Qjy.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX.
Import SourceSemantics.
Import QaT QU Qac Qaj QhI QbY Qab Qat QfS QaE Qa0 Qa9 QbE Qb3 QaD Qau Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QbE Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows QnC.
Import QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc Qh5.
Import QaE QiN.
Import QlO.
Import SiteTracker.
Import Q0l.
Import QkY QgI.
Import QYL.
Import QfO Qas Qa2 Qpy Qac.
Import ProtectedGlobal.
Import QMs QaM QKr Qhl Qb3.
Import Qmv.
Import QiF Qef Qnj QgV Qkb Q7E Qap.
Import Q8O QcDi Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg Qaj QdO QCf Qht.
Import Qbe QaD QbE QaR QT QJ QQ Qab QU QiP QhA QaX Qa0 Qau QcH Qa9 QaT Qat QVk QKD.
Import QAi QQt QRa QcG QbKo Qgk Qby QfF QS7.
Import Qb3z.
Import QnC Qb1Z QbJX.
Import QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 QFt Qkm QJf QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Q8O QbE Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QpI Qmv QcH Q0l QaD Qat Qa0 QaT Qa9 Qb3 QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx Qdx QaR QkY Qau QfO Qht Qac QZJ QcK Qb12 QhA.
Import ProtectedGlobal.
Import Qap QcDi QQ Qaj QT QU QJ Qab QaM QaX QaE QaQ Qqb Qr7 Qbe.
Import QiN QbX Qdv QbM2 Q1Z QPC QxM Q3u Q9N QcE8 QcEr.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
  Theorem Yhk8 {F}{ExtraR:word 64->N->Prop}(head en t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)key ret(jl:word 64):mapped en ->Ya en(strlit "addr")key ->YH child -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n arr+128<=floor ->w2n jl+YP<=w2n written ->YbC en jl ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0 ExtraR/\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory head a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in let Q:=fun u0:state 64 F=>J u0/\Y7 u0 bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(commit,en)=(Some(panSem.Return ret),t) ->Q en ->Q t.
Proof.
intros Map Key Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(Jn&Cap)Fit QK watch J Q Run Qen.
pose proof(proj1 Map)as Code.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhit head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(P:=fun u0:state 64 F=>mapped u0 ->Q u0).
refine(Y3J en t P ret Map Run _ _ _(fun _=>Qen)(YI _ _ _ _ Run Map)).
- intros s z E Ps Mz.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact Mz).
exact(Same0 s z Ms(f_equal(fun x=>(memory x,globals x))E)(f_equal memaddrs E)(f_equal be E)(Ps Ms)).
- intros s z Ms Data Dom Byte Ps _;exact(Same0 s z Ms Data Dom Byte(Ps Ms)).
- intros b u v value Kind At Eval Pu _.
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Pu Mu)as Qu.
destruct Kind as[->| ->];[|pose proof(path_mapped _ _ _ _ Map At)as MuC;pose proof Qu as(((_&_&_&_) &_&StU&_) &_);destruct(evaluate_invariants _ _ _ _ Eval)as(DmU&_&BmU&_);exact(Same0 u v MuC(YSH u v value MuC(YenI u tx fence StU)Eval)DmU BmU Qu)].
pose proof Qu as(((_& (Sc&_) &_&_) &_) &_).
pose proof(proj1 Sc)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u jl).
{ split;rewrite Bind;first[exact Jn|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct Names as(Log&CapG).
exact(Yhk7 commit head en u v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Y1l tab key val value jl Map At Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(unfold Y1l;cbn;lia)ltac:(unfold Y1l;cbn;discriminate) (fun N=>False_rect _(proj1 N eq_refl))Slot Fit QK Tab Ku Value Eval Qu).
Qed.
End QcEs.
Module QcEt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qae Qaa Qad QaM Qab QJ QQ QT QaH QfF ProtectedGlobal.
Import QhA QS7 QRj QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qby Qaa Qb2 Qa9 Qap Qbv.
Import panSem.
Import QKD Qat Qa9 Qmv Qad Qae QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qab QJ Qat Qjy Qbv Qae Qaa Qap Qb2.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qb2 Qbv Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker.
Import Qab QaR QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qat Qa9 Qae QJ Qad Qab QQ QT QaQ.
Import QaR Qlq QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import Qlq Qb2 Qbv QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import QRj Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QWs QiP QhA.
Import QaT.
Import QbNL QVk QyN QnC Qb1Z QKD Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qad SiteTracker Qae Qaa.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc QVk QKD Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E.
Import QsI Qe0 SiteTracker.
Import QaM QpI Qmv Q0l Qat QaT Qa9 QbNL Qb2 Qbv Qlq QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB QHK QyN QaMx QRj QQ Qdx QaR QkY QfO Qht Qad Qae Qaa QZJ QcK Qb12 QhA QJ QaQ QT Qab.
Import ProtectedGlobal.
Import Qap QbNR.
Import QcE0 QxM Q9N QcE2 QcE7.
Open Scope N_scope.
  Theorem Yhk9 {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written -> (forall hp,Yn s hp ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory s(child+n2w j)%w) ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Me Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KRw watch J((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Grow hp H)as(top&Ht&At&Sp1&Sp2&Keep).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
pose proof Keep as Band.
assert(Mw:forall j,j=152 \/j=160 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Jj;apply Band;rewrite Yq by(destruct Jj as[->| ->];change(dimword 64)with 18446744073709551616;lia);destruct Jj as[->| ->];lia. }
assert(LoF:w2n bs<=floor)by lia.
destruct(Yhig _ t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ G a C=>Y0k _ bs tx msg fence first hp owns old fresh warm RT Pre H G a C)LoF BsA BsW Ord Names Dm Bm Band)as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
split.
2:{ destruct(YBr _ bs tx msg fence first hp _ KRw H)as(old&fresh&warm&Bl&Tl&Wl&G&FrS).
apply(FrS t top Ht At(conj Sp1 Sp2)(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm).
intros a C;destruct(Y0k _ bs tx msg fence first hp _ old fresh warm KRw(or_introl Pre)H G a C)as(Lo&Hi).
exact(Band a Lo Hi). }
split;[split;[exact Lt|split;[exact(conj(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)Ixt)|split]]|].
- assert(Wb:forall a:word 64,w2n written<=w2n a ->w2n bs<=w2n a)by(intros ax Wax;lia).
exact(Ywj _ t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a(Wb a Wa)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct W as[->|[->|[->|[->| ->]]]].
+exact(Cw 112(or_introl eq_refl)).
+exact(Cw 168(or_intror(or_introl eq_refl))).
+exact(Cw 176(or_intror(or_intror eq_refl))).
+exact(Mw 152(or_introl eq_refl)).
+exact(Mw 160(or_intror eq_refl)).
- split;[|split;[apply(YFx _ t tx fence StS Dm(Names _(or_intror(or_introl eq_refl))));intros a Lo Hi;apply Band;lia|apply(Yhii _ t bs tx msg fence first owns hp top RT Pre RdS H Ht Sp1 ltac:(lia)Dm Bm);intros a Lo Hi;apply Band;lia]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
pose proof RM as(hR&_&_&_&HR&_&_&_&_&_&_&_&GbR&_).
pose proof(YwQ _ hR hp HR H)as ER;subst hR.
assert(EbR:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E;exact(eq_sym E)).
subst bsR.
split;[exact(Yfv7 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp top RM HR Ht At(conj Sp1 Sp2) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)|].
split;[|exact(Yfv8 _ t bs plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR hp RM HR W152 W160 Dm Bm Band)].
unfold Ybi,load_table in*.
rewrite(Cw 168(or_intror(or_introl eq_refl))),(Cw 176(or_intror(or_intror eq_refl))),(Mw 152(or_introl eq_refl)),(Mw 160(or_intror eq_refl)).
exact(conj Lk168 Lk176).
Qed.
End QcEt.
Module QcEu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qaa QaM QQ Qac Qab QJ Qae Qby Qad.
Import Parameters.
Import Base Classical.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qgk Qby Qae Qaa Qad QaM Qab Qaj QJ QQ QT Qac QaH QfF QU ProtectedGlobal.
Import QhA Qc7 QS7 QRj QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QU Qac Qaj QhI QbY Qab Qat QfS.
Import Qby Qaa Qa9 Qc7 Qkt Qap.
Import panSem.
Import QKD Qat Qa9 Qmv QU Qad Qae QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy QU Qae Qaa Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import QT QU QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qmp Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA Qc7 QFD QdO QEC QHD Qkt QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 Qae QJ Qad Qab QQ QT QU QaQ.
Import QaR QlO.
Import pan_commonProps.
Import QfS QiN.
Import QlO.
Import Qb3z.
Import Qas5.
Import Qatg QCf.
Import QnC Qb1Z QbJX.
Import QJ7 Qb1v Qqf Qb1y Qb1r QF4 QFt Qkm QJf QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI Q0l QAw QeG Qww Qa2.
Import QiB QHK QyN QaMx QRj Qdx QfO QZJ QcK Qb12 QhA.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp QaX Qcs.
Import ProtectedGlobal.
Import Qr7 Qqb.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO Qas Qaa Qab QU QaQ Qr5 Qb3D.
Import Qaj Qac QbX Qbe Qhl.
Import Qa9 Qat QaT QQ Qae Qad Qc7 QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qc7 Qkt Qhl.
Import QBM.
Import QO5.
Import QaR Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qa7 Qaa QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qbp.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU Qaa Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import Qaj QaX QhI QbY QfS Qa9 Qc7 Qkt QO5 QBM Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QaM QbM QSF.
Import QbF Qbp QaT Qat Qhl QR6 Qbe Q7E Qmv QT QJ QQ Qap Qby Qab QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDp Qby QxM Q9N QcEt QcE8 QcE7.
Open Scope N_scope.
  Theorem YhkA {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in let Q:=fun u:state 64 F=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in(forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_get_account)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),last) ->Q last) -> (forall en last v,reached(Yh guestFn_increment_nonce)s(Yh guestFn_modify_state_commit)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->Q en ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return v),last) ->Q last) ->Q s ->Q t.
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr Run watch J Q Getter Commit Qs.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhit head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
set(R:=fun u:state 64 F=>mapped u ->Q u).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
exact(Same0 u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)(Ru Mu)). }
refine(YhiX s t ret R R Ms(fun _=>Qs)Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Ev Ml;exact(Getter en last v At Inh(Ren(path_mapped _ _ _ _ Ms At))Ev).
- intros pre At Rpre;pose proof(Rpre(path_mapped _ _ _ _ Ms At))as(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_).
exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top At Rx Fm Nm High My.
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(Rx Mx)as(Jx&KRx).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YwQ _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(Yhk9 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx).
- intros en last v At Inh Ren Ev Ml;exact(Commit en last v At Inh(Ren(path_mapped _ _ _ _ Ms At))Ev).
Qed.
End QcEu.
Module QcEv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QJ QG QQ QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan QS7 QZJ Qb3 Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qai.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal Qav.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QhI Qan QbY Qab Qat QfS QaE.
Import Qby Qb3 QaD Qa9 QcH Qaq Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QQ QJ QaV QoG Q8O Qav QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc Qav.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QJ Qaq QU Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM Qav QME Qbe QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qwr QaE.
Import ffi.
Import QCB Qav Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ Qad QY Qab QQ QG QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QaE QiN.
Import QlO.
Import Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qaq QY Qad Qac SiteTracker Qca QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc Qav QG Qan Qah Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O QoG Qlc QaE Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI QbK1 Q0l Qb3 Qca QAw QeG Qww Qa2.
Import QiB Qdg QHK QyN QaMx Qdx QfO QZJ QcK Qb12 QhA Qf2.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs.
Import ProtectedGlobal.
Import Qr7 Qqb QaV.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO QY Qas Qab QU QaQ Qr5 QcH Qb3D.
Import Qaj Qac QbX Qbe Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qaq Qad Qau QT Qa6 Qc1 QJ QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 Qae2.
Import Qhl.
Import QaR QaD Qat Qa9.
Import QaT Qa6 Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap Qau Qa7 QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp Qai.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qav.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qf2 Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qaeg Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qaeg Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx Qdg QjF QBh Qj5 Qdc.
Import ProtectedGlobal Qav Qa6.
Import Qaj QaX QhI QbY QfS QaE Qa9 QcH Qc1 Qa2 Qpy QMs.
Import Qaq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qah QoG Qa7 Qan Qai QaM QbM QSF.
Import QbF Qbp QaD QaT Qat Qau Qb3 Qhl QR6 Qbe Q7E Qmv QG QT QJ QY QQ Qap Qby Qab QU Qac Qad.
Import Parameters.
Import Qby Qbe.
Import QH5 ProtectedGlobal.
Import QoG Q8O.
Import SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB Qav QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV Qaq QJ QY QaV QG Qad QbKm.
Import Q9K QaT Qau.
Import Qaq ProtectedGlobal.
Import QgV QcG QJs QxM Qby QfO QaR QaD Qas Qb3 Qac Qht.
Import QhA Q8O QcDi QQ QaM QaX QaE Qqb Qr7.
Import QiN QbX Qdv QyN QpI QG Qlc QcK QY QbK1.
Import QT QU Qap QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 QaV Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import QoG QaV Q8O Qaq QyN Qav Qan QG QeQ QiZ Qai Qdc QT QU QaM QQ Qac Qab QJ QY Qad Qby QbM0 QcDo QxM Q9N QcEk QcEs QcEu.
Open Scope N_scope.
  Lemma YhkB {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YfrC(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem YhkC {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth Yjr hs ->reached Yev st Yjr hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yjr hs p u ->YbC u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in forall q xs u b ls rt o t,lreach Yjr hs q u ->YJ q(strlit "increment_nonce")xs ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ Path)as Ru.
pose proof(Ybz _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(YhkB call t o Mc Ev Fin)as[ret ->].
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
refine(YhkA head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR ret Mc Pre Ord BsA ArrF BsW Fr Ev _ _ Live).
- intros x y v Rx Inh Qx Evx.
exact(Yhjt(Yh guestFn_increment_nonce)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH(Inh key Addr)Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rx Evx Qx).
- intros x y v Rx Inh Qx Evx.
pose proof(reached_trans _ _ _ _ _ _ Inside Rx)as Rvx.
pose proof(path_mapped _ _ _ _ Mc Rx)as Mx.
refine(Yhk8 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx(Inh key Addr)Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK Evx Qx).
Qed.
End QcEv.
Module QcEw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qau Qgk Qby Qae Qaa Qad QaM Qab QJ QQ QT QaH QfF QU ProtectedGlobal.
Import QhA QS7 QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QU QhI QbY Qab Qat QfS.
Import Qby Qaa Qa9 QcH Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qab QJ Qat Qjy QU Qae Qaa Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA QcB Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import QcB Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker.
Import Qab QaR QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qau Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QcB QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qat Qa9 Qau Qae QJ Qad Qab QQ QT QU QaQ.
Import QaR QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QfO QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qad SiteTracker Qae Qaa QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QcB Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI Q0l QAw QeG Qww Qa2.
Import QiB QHK QyN QaMx Qdx QfO QZJ QcK Qb12 QhA.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp QaX Qcs.
Import ProtectedGlobal.
Import Qr7 QcB QJl Qqb.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO Qas Qaa Qab QU QaQ Qr5 QcH Qb3D.
Import QbX Qbe Qhl.
Import Qa9 Qat QaT QQ Qae Qad Qau QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import QaR Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import QcB Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau Qa7 Qaa QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU Qaa Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import QaX QhI QbY QfS Qa9 QcH Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QU QkO QbX QtK QmZ Qap.
Import MessageFields Qaa.
Import QIY.
Import Qab Qae.
Import Qa7 QT QaM QbM QQ QSF QJ.
Import QbF Qbp Qad QaT Qat Qau Qhl QR6 Qbe Q7E QbjT Q67 Qmv QxM Q9N QcEt QcE7.
Open Scope N_scope.
  Theorem YhkD {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->exists en fin,reached(Yh guestFn_set_code)s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin/\ J en/\Y7 en bs tx msg fence first(fun b len=>(owns b len \/Kx b len) \/(b=hp/\len=32)) /\ (forall x,YcI hp 32 x ->YD hp 32 x).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run watch J(Js&KR).
pose proof Js as((_&_&Tb&_) &_).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&_).
pose proof(YwQ _ hq hp Hq H)as E;subst hq.
destruct(Yfre s t hp clen st pad frontier ret Ms H Cap Clen KS Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&Names&Dm&Bm&Keep&Eu&Back).
assert(Ate:aligned 3(Yac hp(n2w 32))=true)by exact(YmB _ _).
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Lo Hi;apply Keep;[lia|left;exact Hi]).
pose proof KR as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory en(child+n2w j)%w=memory s(child+n2w j)%w).
{ intros j Jj.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
apply Keep;rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);[lia|right;lia]. }
assert(Grow:forall h,Yn s h ->exists top,Yn en top/\aligned 3 top=true/\w2n h<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory en a=memory s a).
{ intros h Hh0;rewrite(YwQ _ h hp Hh0 H);exists(Yac hp(n2w 32)).
split;[exact Top|split;[exact Ate|split;[lia|split;[exact(proj2 Span)|exact Band]]]]. }
destruct(Yhk9 head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Ms Pre Ord BsA ArrF BsW Grow Names Dm Bm Cw KR Js)as(Je&_).
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split;[exact Je|split]]]]]]].
- exact(YgqF s en bs tx msg fence first hp(Yac hp(n2w 32))_ 32 ltac:(lia)KR(or_introl Pre)H Top Ate ltac:(lia)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band).
- intros x(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End QcEw.
Module QcEx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY Qas Qau Qgk Qby Qae QZ Qaa Qad QaM Qab Qaj QJ QQ QT Qac QaH QfF QU ProtectedGlobal.
Import QhA QS7 QRj QZJ Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa.
Import lemmas.
Import QU Qac Qaj QhI QbY Qab Qat QfS.
Import Qby QZ Qaa Qa9 QcH Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QZ QQ QJ Q8O QT.
Import extra.
Import QT Qad QQ Qaj Qab QJ Qat Qjy QZ QU Qae Qaa Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA QcB Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import QcB Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qaa Qas Qhl.
Import SiteTracker Qac.
Import Qab QaR QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qae Qwr.
Import ffi.
Import QCB Qb1K Qb1M Qb1Z Qdc QcB QaM Qh5 Qmv Q7E Qas Qaa QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QaR QcH QlO.
Import pan_commonProps.
Import Qas QfS QiN.
Import QlO.
Import Q0l.
Import QZJ QfO QkY QcK Qb12 Qb3z QkM QaM.
Import ProtectedGlobal.
Import QRj Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ Qad Qac SiteTracker Qae Qaa QU QZ.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc QcB Qdx QpI Qaj QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI Q0l QAw QeG Qww Qa2.
Import QiB QHK QyN QaMx QRj Qdx QfO QZJ QcK Qb12 QhA.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp QaX Qcs.
Import ProtectedGlobal.
Import Qr7 QcB QJl Qqb.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR QiF Qef Qnj Qha QgV Qkb QiP Q7E QkM Qap.
Import QdO Qas Qaa QZ Qab QU QaQ Qr5 QcH Qb3D.
Import Qaj Qac QbX Qbe Qhl.
Import Qa9 Qat QaT QQ Qae Qad Qau QT QJ.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qae2.
Import Qhl.
Import QaR Qat Qa9.
Import QaT.
Import Qby.
Import QbF.
Import QaH.
Import Qaj.
Import QgM QaM Qwt.
Import ProtectedGlobal.
Import QcB Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau QZ Qa7 Qaa QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU Qaa QZ Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu QkM.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc.
Import ProtectedGlobal.
Import Qaj QaX QhI QbY QfS Qa9 QcH Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa7 QaM QbM QSF.
Import QbF Qbp QaT Qat Qau Qhl QR6 Qbe Q7E Qmv QT QJ QQ Qap QJl Qby Qab QZ QU Qac Qad Qae Qaa.
Import Parameters.
Import QcDk Qby QxM Q9N QcEw QcEt QcE8 QcE7.
Open Scope N_scope.
  Theorem YhkE {F}{ExtraR:word 64->N->Prop}(head s t:state 64 F)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)hp clen ptr st pad frontier ret:mapped s ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->YH child ->w2n frontier<=w2n bs ->Yn s hp ->Ya s(strlit "code_len")clen ->Ya s(strlit "code")ptr ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in let Q2:=fun u:state 64 F=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/(Kx b len \/(b=hp/\len=32)))in(forall en x y v tab desc,reached(Yh guestFn_set_code)s YiK en ->reached YiK en(Yh guestFn_jset)x -> (forall q,YcI hp 32 q ->YD hp 32 q) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->Q2 x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q2 y) -> (forall en b x y v,reached(Yh guestFn_set_code)s YiK en ->(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached YiK en b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q2 x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q2 y) ->J s/\Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros Ms Pre Ord BsA ArrF BsW Fr FrB H Clen Code KS Run watch J Q2 Publish Account Ps.
destruct(YhkD head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen st pad frontier ret Ms Pre Ord BsA ArrF BsW Fr FrB H Clen KS Run Ps)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&KRen&Words).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q2 x ->Q2 y).
{ intros x y Mx Eq Dm Bm;exact(Yhit head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Q2en:Q2 en).
{ split;[exact Jen|].
refine(Yen en bs tx msg fence first _ _ _ KRen).
intros b0 len0[O|[Kb|Hb]];[left;left;exact O|left;right;exact Kb|right;exact Hb]. }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2(proj1 Jen)))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(Q2fin:Q2 fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
refine(YhiQ en Q2 tx ptr clen hp Men _ _ _(fun x y v tab desc R T K V S Qx E=>Publish en x y v tab desc Visit R Words T K V S Qx E) (fun b x y v Kind R Inh Qx E=>Account en b x y v Visit Kind R(fun key K=>Inh key(AddrEn key K))Qx E)fin ret Ts Hh CodeEn Hc Eu Q2en).
- intros x y My E Qx.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
exact(Same0 x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Qx).
- intros x(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm Nm High(Jx&KRx).
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YwQ _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(Yhk9 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>Kx b len \/(b=hp/\len=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord BsA ArrF BsW Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx). }
pose proof(YI _ _ _ _ Eu Men)as Mf.
destruct(Same0 fin t Mf(f_equal(fun z=>(memory z,globals z))Back)(f_equal memaddrs Back)(f_equal be Back)Q2fin)as(Jt&KRt).
split;[exact Jt|].
refine(Yen t bs tx msg fence first _ _ _ KRt).
intros b0 len0[O|Kb];[left;exact O|right;left;exact Kb].
Qed.
End QcEx.
Module QcEy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa Qaw QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qad QaM Qdg QY Qab Qaj QJ QG QQ QN QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan QS7 QZJ Qb3 Qap QyN Qmv QKD QHK QVk.
Import alignment.
Import Qai.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qad Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac Qaj QhI Qan QbY Qab Qat QfS QaE Qa0.
Import Qby Qb3 QaD Qa9 QcH Qaq Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad QQ QJ QaV QoG Q8O Qav QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qat Qjy QU QaD Qau Qap.
Import asm.
Import Qk2 Qlc Qav.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qad QY.
Import QaV Qaq Qac.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import Qf2 SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 QaT Qat QcH QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef Qav.
Import Classical.
Import QJ Qaq QU Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM Qav QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT Qa0 QjJ QCJ QRY Qau Qat Qwr QaE.
Import ffi.
Import QCB Qav Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas Qa0 QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau QJ Qad QY Qab QQ QG QN QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QaE QiN.
Import QlO.
Import Q0l.
Import Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qbe QaD QaR Q7E QiP QhA Qa0 QcH.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qaq QY Qad Qac SiteTracker QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qf9 Qdc Qav QG Qan Qah Qdx QpI Qaj QaV QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O QoG Qlc QaE Qdc.
Import QdH QoT.
Import QmZ.
Import QkO Qf0.
Import QsI Qe0 SiteTracker.
Import QaM QpI QbK1 Q0l Qb3 QAw QeG Qww Qa2.
Import QiB Qdg QHK QyN QaMx Qdx QfO QZJ QcK Qb12 QhA Qf2.
Import Qgk QaH Qa3 QaP.
Import FrameIterationWork.
Import Qbp Qav QaX Qcs.
Import ProtectedGlobal.
Import Qr7 QJl Qqb QaV.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO QY Qas Qab QU QaQ Qr5 QcH Qb3D.
Import Qaj Qac QbX Qbe Qhl.
Import Qa9 QaD Qat QaT Qa0 Qaw Qan Qah QQ Qai Qaq Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 Qae2.
Import Qhl.
Import QaR QaD Qa0 Qat Qa9.
Import QaT Qa6 Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq Qav QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qad Qbe QU Qap Qau Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import Qa0 QaD QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp Qai.
Import Qwz QiK Qil QjF.
Import QbCW QaR Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qav.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qf2 Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qa9G QF7 Qa3C Qaj.
Import QBh.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap QQ Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx Qdg QjF QBh Qj5 Qdc.
Import ProtectedGlobal Qav Qa6.
Import Qaj QaX QhI QbY QfS QaE Qa9 QcH Qc1 Qa2 Qpy QMs.
Import Qaq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO Qaw.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qa0.
Import Qah QoG Qa7 Qan Qai QaM QbM QSF.
Import QbF Qbp QaD QaT Qat Qau Qb3 Qhl QR6 Qbe Q7E Qmv QG QT QN QJ QY QQ Qap QJl Qby Qab QU Qac Qad.
Import Parameters.
Import Qby Qbe.
Import QH5 ProtectedGlobal.
Import QoG Q8O.
Import SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB Qav QT QU Qlc QaMx Qaw Qah QaQ QQ QZJ Qc1 Qai QarB QgV Qaq QJ QY QN QaV QG Qad QbKm.
Import Q9K QaT Qa0 Qau.
Import Qaq ProtectedGlobal.
Import QgV QcG QJs QxM Qby QfO QaR QaD Qas Qb3 Qac Qht.
Import QhA Q8O QcDi QQ QaM QaX QaE Qqb Qr7.
Import QiN QbX Qdv QyN QpI QG Qlc QcK QY QbK1.
Import QT QN QU Qap QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 QaV Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import QoG QaV Qby Q8O QJl Qaq QyN QU QT QN QJ Qav Qad Qan QG QY QQ Qaw QeQ QiZ Qai Qdc QcDo QbMM QbF9 Q2c QxM Q9N QcEk QcEs QcE8 QcEr QcEx.
Open Scope N_scope.
  Lemma YhkF {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_set_code,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_set_code,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz code_member(proj1 code_avoids_evm)(Yh guestFn_set_code)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
Theorem YhkG {ExtraR:word 64->N->Prop} input ctxt s0 k(head hs edel depth after:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth Yjr hs ->reached Yev st Yjr hs ->panSem.code edel=Yi ->reached YcL edel Yjr hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yjr hs p u ->YbC u jl) ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ExtraR/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in forall q xs u b ls rt o t,lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->J call/\Y7 call bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros D start AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames watch J q xs u b ls rt o t Path Here Enter call Ev Fin Cut Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ Path)as Ru.
pose proof(Ybz _ hs q u _ xs b ls rt Ru Here Enter)as Inside.
destruct(YfVo edel u q xs b ls rt Cdel(reached_trans _ _ _ _ _ _ Rdel Ru)Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Inside)as RcallS.
pose proof(path_mapped _ _ _ _ M RcallS)as Mc.
destruct(YhkF call t o Mc Ev Fin)as[ret ->].
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtD RDh)Ru))as Mu.
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
pose proof Live as(((_&_& (hp&a0&b0&H&Al&Cap&_) &_) &_) &_).
pose proof(Y6j start call M(Yaa _ _ _ D)RcallS)as KS.
assert(QK2:forall x,YcI key 20 x ->exists b len,(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))b len/\YD b len x).
{ intros x W0;destruct(QK x W0)as(b1&len1&Kb&C);exists b1,len1;split;[left;exact Kb|exact C]. }
refine(YhkE head call t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR hp clen ptr YcZ YcY YG ret Mc Pre Ord BsA ArrF BsW Fr FrB H Hlen Hcode KS Ev _ _ Live).
- intros en x y v tab desc Vis Rj Words T K V S Q2x Evj.
pose proof(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ Vis Rj))as Rvx.
destruct(JNames _ _ Rvx)as(Log&CapG).
pose proof Q2x as(_&KR2).
pose proof KR2 as(hx&_&_&_&_&_&Limx&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
destruct(Bnd hp 32(or_intror(or_intror(conj eq_refl eq_refl))))as(_&_&Hb).
assert(FitH:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
exact(Yhk7 YiK head en x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR(Build_record_table 48 32 32 8)tab hp desc v jl(path_mapped _ _ _ _ Mc Vis)Rj Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW Log CapG ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(cbn;lia)ltac:(cbn;discriminate) (fun N=>False_rect _(proj2 N eq_refl))S FitH(fun q0 W0=>ex_intro _ hp(ex_intro _ 32(conj(or_intror(conj eq_refl eq_refl))(Words q0 W0))))T K V Evj Q2x).
- intros en b1 x y v Vis Kind Rb Inh Q2x Evb.
pose proof(Inh key Addr)as Ax.
pose proof(reached_trans _ _ _ _ _ _ Vis Rb)as Rcx.
pose proof(path_mapped _ _ _ _ Mc Rcx)as Mx.
destruct Kind as[-> | ->].
+exact(Yhjt(Yh guestFn_set_code)input ctxt s0 k head call t x y depth after(Some(panSem.Return ret))v child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDh Inside)(reached_trans _ _ _ _ _ _ Rsth Inside)U P Room Sp0 Keys BsH Ax Fit QK2 Sub Fr Own Pre BsA ArrF BsW Ord Ev Cut Rcx Evb Q2x).
+pose proof(reached_trans _ _ _ _ _ _ Inside Rcx)as Rvx.
assert(Same0:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 -> (J x0/\Y7 x0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))) ->J y0/\Y7 y0 bs tx msg fence first(fun b0 len0=>owns b0 len0 \/(Kx b0 len0 \/(b0=hp/\len0=32)))).
{ intros x0 y0 Mx0 Eq Dm Bm;exact(Yhit head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx0 Pre Ord Eq Dm Bm). }
refine(Yhk8 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b0 len0=>Kx b0 len0 \/(b0=hp/\len0=32))bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR key v jl Mx Ax Fr Sub Pre Ord OwnLog JLo JHi JArr ArrF JW(JNames _ _ Rvx)Fit QK2 Evb Q2x).
Qed.
End QcEy.
Module QcEz.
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
Import alignment.
Import Qat QfS Qae QaJ QaD QaT Qa9 QU QY QQ QT QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QaD QZ QT QU QiN QQ Qac Qab QaJ Qae Qad QaR QlO QCf QfO QWs Qht.
Import QKD Qaq SiteTracker QXd Qy4 QaV QG ProtectedGlobal Qmv QJ Qa9 Qat.
Import panLang.
Import QVk QaT QWs.
Import extra.
Import ffi.
Import QT QY QJ Qqb.
Import panSem.
Import QKD Qat Qa9 Qmv QU Qad Qae QZ QQ QJ QaV Q8O QT.
Import lemmas.
Import Qae Qad QQ Qab Qat Qjy QZ Qfu.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import QaT QG QZ QU Qac QhI QbY Qab Qat QfS Qa9 Qbv QaD QaJ Qae Qap Qb2 Qg7.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import QaV Qaq Qac.
Import Qvw PlacedSites.
Import Qye Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas.
Import SiteTracker.
Import QEH.
Import QiN QTA QjJ QCJ QRY Qwr.
Import Qby.
Import QCB Qb1K Qb1N Qb1M Qb1Z Qdc Qh5 Qawt.
Import Qb4T Qawp Qb52 Qb53.
Import Qb54 QlO.
Import QfO QdO QWs Q0l.
Import QkY QfA Qht Qbe QgI.
Import QYL.
Import QSw QKD QVk Qmv QaR QZM QiF Qef Qnj Qha QgV Qkb QiP QaJ QaQ.
Import Q7E Q9Y QkM.
Import QT QU QQ QZ Qap Qa2 Qpy Qa7 QaZ Qac Qbv QG.
Import Qb2 ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qaq Qad Qhl QaD QaT Qat QhA Qae Q8O QJ QaV QY QcDi QcDW QsA Qy4 Qg7 Qfu QcDU QcDx QxM Q9N.
Open Scope N_scope.
  Theorem YhkH {F}(hw head u t:state 64 F)ls(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)(start:state 64 F)q args body rt o initial key0:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u0:state 64 F=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u0(fun b len=>b=key0/\len=24) /\ (registered_scan_tables u0 bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u0 msg) /\ Yjf u0 written second/\forall a,watch a ->memory u0 a=memory hw a) /\ Yv3 u0 bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u0 tx fence/\Ydl u0 tx in J(set_locals ls(dec_clock u)) /\Y7(set_locals ls(dec_clock u))bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->J t/\Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Proof.
intros M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 FW watch Outside J(Je&KR).
pose proof Je as((Lay& (Sc&Ix) &Tb&Wt) &PL&StS&RdS).
set(entry:=set_locals ls(dec_clock u))in*.
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YqA _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
assert(Kc:forall c,watch c ->memory t c=memory entry c)by(intros c Wc;exact(Kept c(Outside c Wc))).
split.
2:{ exact(YhiN entry t bs tx msg fence first owns(fun b len=>owns b len \/Kx b len)hp stop KR(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm). }
split;[split;[exact Lt|split;[exact(conj Sct Ixt)|split;[exact Tbt|]]]|].
- intros a Wa;rewrite(Kc a Wa);exact(Wt a Wa).
- split;[|split;[apply(YFx entry t tx fence StS Dm TG);intros cS LoS HiS;apply Kept;left;lia|exact(Yhie head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args _ rt _ initial key0 M0 Base Global W S Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)RdS)]].
destruct PL as(RM& (Lk168&Lk176) &W152&W160).
set(mtrR:=YS bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)fenceR firstR)in*.
change(Y7 entry bsR txR msg fenceR firstR mtrR)in RM.
pose proof(proj1 Sc)as RTs.
pose proof RTs as(h1&_&_&_&H1&_&_&_&_&_&_&_&Gbs&Gts&_).
pose proof RM as(h2&_&_&_&H2&_&_&_&_&_&_&_&GbR&GtR&_).
assert(Eb:bsR=bs)by(rewrite Gbs in GbR;injection GbR as E0;exact(eq_sym E0)).
assert(Et:txR=tx)by(rewrite Gts in GtR;injection GtR as E0;exact(eq_sym E0)).
subst bsR txR.
assert(Mono0:forall x y,Yn entry x ->Yn entry y ->w2n x<=w2n y)by(intros x y Hx Hy;rewrite(Yne entry x y Hx Hy);lia).
pose proof(Yhi1 entry entry bs tx msg fence first fenceR firstR _ mtrR RTs RM Mono0)as RMs.
pose proof(YrV entry bs tx msg fence first _ _ RTs RMs)as KR2.
pose proof(YhiN entry t bs tx msg fence first owns(fun b len=>owns b len \/mtrR b len)hp stop KR2(fun b len O=>or_introl O)H Read Ht At Span BG TG Dm Bm)as KR2t.
pose proof(Yen t bs tx msg fence first _ mtrR(fun b len O=>or_intror O)KR2t)as RTm.
assert(Mono:forall h1 h2,Yn entry h1 ->Yn t h2 ->w2n h1<=w2n h2).
{ intros x y Hx Hy;rewrite(Yne entry x hp Hx H),(Yne t y stop Hy Ht);exact(proj1 Span). }
pose proof(Yhi1 entry t bs tx msg fenceR firstR fence first mtrR mtrR RM RTm Mono)as RMt.
destruct(YBr entry bs tx msg fence first hp _ KR2 H)as(o2&f2&w2&Bl2&Tl2&Wl2&G2&_).
assert(G2w:Ydn entry hp owns((o2++f2)++w2)).
{ split;[|exact(proj2 G2)];intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(or_introl O))]. }
assert(WL:forall off,(off=152 \/off=160) ->YbO entry msg off ->YbO t msg off).
{ intros off Off Lw.
pose proof Lw as(h0&r0&S0&T0).
destruct(Yhhy entry msg w2 Wl2 off r0 Off S0)as(w&Iw&Aw).
assert(Iw2:List.In w((o2++f2)++w2))by(apply in_or_app;right;exact Iw).
pose proof(proj1(proj1 G2 w Iw2))as Rw.
assert(Sw:Yl entry msg off=Word(Yo w))by(rewrite Aw;exact S0).
pose proof(conj Rw(Yf6r entry msg off hp w Lw Sw Rw))as Tw.
assert(Wo:watch(msg+n2w off)%w)by(destruct Off as[-> | ->];[right;right;right;left|right;right;right;right];reflexivity).
exists hp,w;split.
- unfold Yl in*;rewrite(Kc _ Wo);exact Sw.
- apply(Yfc entry t hp w Tw Dm Bm).
intros b len cell Seg C.
exact(Read hp o2 f2 w2 H Bl2 Tl2 Wl2 G2w cell(or_intror(or_intror(or_intror(ex_intro _ w(ex_intro _ b(ex_intro _ len(conj Iw2(conj Seg C))))))))). }
split;[exact RMt|split;[|exact(conj(WL 152(or_introl eq_refl)W152)(WL 160(or_intror eq_refl)W160))]].
unfold Ybi,load_table in*.
assert(W168:watch(child+n2w 168)%w)by(right;left;reflexivity).
assert(W176:watch(child+n2w 176)%w)by(right;right;left;reflexivity).
assert(W152':watch(msg+n2w 152)%w)by(right;right;right;left;reflexivity).
assert(W160':watch(msg+n2w 160)%w)by(right;right;right;right;reflexivity).
rewrite(Kc _ W168),(Kc _ W176),(Kc _ W152'),(Kc _ W160').
exact(conj Lk168 Lk176).
Qed.
End QcEz.
Module QcF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY QN QT Qbo QaV QcK QyN QXd.
Import SourceSemantics Parameters.
Import QKD QbJa QfO Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Import Q7E Qbe Qas Qap QcDJ.
Import list.
Import pan_commonProps.
Import Qaz Qan.
Import alignment.
Import Qat Qau QfS Qae QaD QaT Qa9 QU QY QQ QN QT QJ QaQ QaR QaE QiN QdO Qas.
Import Base.
Import words alignment.
Import QaD QT QU QaE QiN QQ Qac Qab QN Qau Qae Qad QaR QlO QCf QfO Qb3 Qht.
Import QKD Qaq SiteTracker QXd QaV QcH QG ProtectedGlobal Qmv QJ Qa9 Qat.
Import QVk QaT.
Import extra.
Import ffi.
Import QT QN QY QJ Qqb.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QQ QJ QaV Q8O QN QT.
Import lemmas.
Import Qae Qad QQ Qaj Qab Qat Qau Qjy Qaz Qai.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah QaT QG Qaw QU Qac Qaj QhI Qan QbY Qab Qaz Qat QfS QaE Qa9 Qb3 QaD Qae Qau Qap.
Import asm.
Import Qk2 Qlc.
Import alist.
Import QT QN QU QaQ Qap.
Import QaG QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import QaV Qaq Qac.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QeS Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas Qaz QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker QeS Qke.
Import Qae Qef.
Import Classical.
Import QbX Qqb.
Import QD2 QpM QME QC5.
Import QwW Qmz FirstDirectRows.
Import Qa6.
Import QiN QTA QjJ QCJ QRY Qwr QaE.
Import QCB Qb1K Qb1N Qb1M Qb1c Qh5.
Import QlO.
Import Q0l.
Import QgI.
Import QYL.
Import QiF Qnj QgV Qkb.
Import Qc1.
Import Qa2 Qpy.
Import QMs QKr Qhl Q8O QcDi Qa7 QmZ Qha.
Import Qas5.
Import Qatg QdO QCf QaQ Qr7.
Import QsI Qlc QcDJ QbK1.
Import QcDj QAi QQt QRa QcG QbKo QaD Qas Qgk Qby QaH QfF Qai Qaz QS7 QXd.
Import QaG Qdg QZJ QfO Qht QaR QkY QcK Qb12 Qb3z Qbe Qb3 QaM.
Import ProtectedGlobal.
Import Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z Qaw QKD Qmv Qat Qau Qa9 QbJX QbJa Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QN QT QJ Qaq QY Qad Qac SiteTracker Qae QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf QeS Qdc QG Qan Qah Qdx QpI Qaj QaV Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O Qlc.
Import QVk QKD QaE SiteTracker Qdc.
Import QeS.
Import QdH QoT.
Import QmZ.
Import QkO Qf0 Q7E Q0l Qb3 QAw QeG Qww Qa7 Qa2.
Import QiB Qdg QHK QyN QaMx Qdx QaR QkY QfO Qht QZJ QcK Qb12 Qbo QhA QaV.
Import Qmv Qgk QaG QaH Qa3 QaP.
Import Qap FrameIterationWork.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Import Qr7 QdO QY Qas Qab QU QaQ Qr5 QcH Qb3D.
Import Qaj Qac QbX Qbe Qaz Qhl.
Import Qa9 QaD Qat QaT Qaw Qan Qah QQ Qai Qaq Qae Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah Qaw.
Import ProtectedGlobal.
Import Qaq QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QaH.
Import Qby.
Import QaD QV0.
Import Qg2 Qmv Qjy Qqb.
Import QEx Qj5 QaP QR7.
Import Qau Qbp Qai.
Import Qwz QiK Qil QjF.
Import QoL.
Import QbCW QaR Q1E Qaz QfW Ql5 QXc.
Import SiteTracker.
Import Qae.
Import QaQ.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qad Qbu QmD QQi.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QPP QG QQh Qow Qaq Quj QbX QCu Qcs QtL QVW QY Qa3 Qab.
Import QaV Qkz.
Import Qbo Qa9G QF7 Qa3C Qaj.
Import QBh.
Import Qaw Qah QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU Qap QQ Qa7 QaG Qgp Qvj Qbe Qa2 Qarr QJ Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import QaQ Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import QiB QaV Qdx Qbo Qdg QjF QBh Qj5 Qdc.
Import ProtectedGlobal Qa6.
Import Qaj QaX QhI QbY QfS QaE Qa9 QcH Qc1 Qa2 Qpy QMs.
Import Qaq QKr.
Import Q1c.
Import QaH FrameIterationWork.
Import QaP Qa3 QK4 QCO Qaw.
Import QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qah Qa7 Qan Qai QaM QbM QSF.
Import QbF Qbp QbAR QoL QaD QaT Qat Qau Qb3 QaG Qaz Qhl QR6 Qbe Q7E Qmv QG QT QN QJ QY QQ Qap Qby Qab QU Qac Qad Qae.
Import Parameters.
Import Qby Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB QT QU Qlc QaMx Qaw Qah QaQ QQ QZJ Qc1 Qai QarB QgV Qaq QJ QY QN Qae QaV QG Qad QbKm.
Import Q9K QaT Qau.
Import QhA.
Import Qaq Qbo ProtectedGlobal QcK.
Import QgV QcG QJs QxM Qby QfO QaR QaD Qas Qb3 Qac Qht QcDi QQ QG QY QaM QaX QaE Qqb Qr7 Qae.
Import QiN QbX Qdv.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 QaV Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import QaV Q8O Qaq QyN Qan QG Qaw QeQ QiZ Qai Qdc QT QU QaM QQ Qac Qab QJ QY Qae Qad QN Qby.
Import QbJa QcDj QbK1 QeS QcDt QxM Q9N QcEg QcE8 QcEi QcEj QcEv QcEy QcEz.
Open Scope N_scope.
  Lemma YhkI f:YLN f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YLN,Yfjl in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Theorem YhkJ input ctxt s0 k(head hs edel head0 depth after last:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF nib key jl initial:word 64)(lower:N)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth Yjr hs ->reached Yev st Yjr hs ->reached QG.entry_call start Yev st ->panSem.code edel=Yi ->reached YcL edel Yjr hs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) ->w2n bsF<=w2n Yy ->Ya hs(strlit "authority")key ->w2n key+20<=dimword 64 ->(forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n bs -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs)) ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall p u,reached Yjr hs p u ->YbC u jl) -> (forall p u,reached Yjr hs p u ->YF u child) ->reached QG.entry_call start Yg9 head0 ->Ya head0(strlit "written")written ->Ya head0(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->lreach Yg9 head0 Yjr hs ->Yn head0 initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun b len=>b=key/\len=24) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in let Q:=fun u:state 64 HostMemory.HostMemory=>J u/\Y7 u bs tx msg fence first(fun b len=>owns b len \/Kx b len)in evaluate(Yjr,hs)=(r,last) ->YaX r ->lower<=clock last ->Q hs ->Q last.
Proof.
intros D start AtD Eqd Lay RDh Rsth Visit Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB KeysB OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JW JNames ActiveAll Global0 W S Dist FWb LexBody Init InitCap watch Outside J Q Run Flow Cut Qhs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ AtD RDh)as RvS.
pose proof(path_mapped _ _ _ _ M RvS)as Mh.
assert(Same0:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dm Bm;exact(Yhit head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm). }
assert(Writer:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr hs q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Q call ->Q t).
{ intros q f xs u b ls rt o t Wf Lex Here Enter call Ev Fin Cut' Live.
pose proof(Y8 _ _ _ _ Lex)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ RvS Ru))as Mu.
destruct(YhkI f Wf)as[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj1 no_selection_calls_in_body)in InA;destruct InA.
- exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj2 no_selection_calls_in_body)in InA;destruct InA.
- exact(Yhjr input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_introl eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhjo head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj2 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- exact(Yhjo head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mu(ActiveAll _ _ Ru)Fr Own Ord Pre(proj1 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- assert(KeyU:Ya u(strlit "authority")key).
{ destruct selection_shapes as(_&_&_&_&_&_&_&Keep).
unfold Ya in*;rewrite(YjI _ _ _ _ _ Keep Lex);exact Auth. }
exact(YhkH head head0 u t ls child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR start q xs b rt o initial key M(Yaa _ _ _ D)Global0 W S Dist(Yqu _ _ _ _ _ _ LexBody Lex)Here Enter Ev Fin Init InitCap KeyU FWb Outside Live).
- exact(Yhjr input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord q _ xs u b ls rt o t(or_intror eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhjs input ctxt s0 k head hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st D Visit Rsth KeysB Fr Sub OwnKb KLo KHi KeyArr ArrF KW Pre Ord q xs u b ls rt o t Lex Here Enter Ev Fin Live).
- exact(YhkG input ctxt s0 k head hs edel depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth Cdel Rdel U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord FrB OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live).
- exact(YhkC input ctxt s0 k head hs depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF nib key jl lower D AtD Eqd Lay RDh Rsth U P Room Sp0 Keys BsH Auth Fit QK Sub Fr Own Pre BsA ArrF BsW Ord OwnLog JLo JHi JArr JW JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live). }
exact(YhiP hs last r Q lower Mh Run Flow Cut Same0(Yhjq head start hs child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR lower M RvS Pre Ord Fr Own Outside Writer)Writer Qhs).
Qed.
End QcF0.
Module QcF1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QfO Qht QcG QaR QbKo QkY QaD Qas Qau Qgk Qby Qae Qad QaM Qdg QY Qab Qaj QJ QG QQ QN QT Qac QaH QfF QU Qah Qai ProtectedGlobal.
Import QhA Qan Qaz QaG QS7 QZJ Qb3 Qap QXd QyN Qmv Qbo QKD QHK QVk.
Import alignment.
Import Qaz Qai.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qa6 Qaj QQ QY QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qaj QhI Qan QeI QbY Qab Qaz Qat QfS QaE.
Import Qby Qb3 QaD Qa9 QcH Qc1 Qau Qap.
Import panSem.
Import QKD Qat Qa9 Qau Qmv QU Qad Qae QQ QJ Q8O QN QT.
Import extra.
Import QN QT Qad QQ Qaj Qab QJ Qat Qjy QU QaD Qae Qau Qap.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ Qap.
Import QaG QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad QY.
Import Qac.
Import Qbo Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA QH5 Qan Qah Qa6 Qef Qc1 Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA QFD QdO QEC Qau QaT Qat QcH QMa QaM QaX QhI QeI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QeI Qa6 QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qan Qqf QD2 Qap QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker Qac.
Import Qab QaD Qb3 QaR Qa6 QQ.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qau Qat Qae Qwr QaE.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qan Qdc QaM Qh5 Qmv Q7E Qas QaT.
Import QfO Qht QdO Qac Qat Qa9 Qau Qae QJ Qad QY Qab QQ QG QN QT QU QaQ.
Import QaR QaD Qb3 QcH QlO.
Import pan_commonProps.
Import Qas QfS QaE QiN.
Import QlO.
Import QXd Q0l.
Import QaG Qdg QZJ QfO QkY QcK Qb12 Qb3z Qb3 QaM.
Import ProtectedGlobal.
Import Qa7 QmZ Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf Qht Qaz Qbe QaD QaR Q7E QiP QhA QcH.
Import QaT.
Import QVk QyN QnC Qb1Z QKD Qmv Qat Qau Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r QeI Qef.
Import QN QT QJ QY Qad Qac SiteTracker Qae QU.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QG Qan Qah Qdx QpI Qaj Qbo QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import Qa6 QVk QKD QaE Qaz Qdc Qas.
Import QdH QoT.
Import QmZ.
Import QkO Q7E.
Import QsI Qe0 SiteTracker.
Import QXd QpI QbK1 Q0l QaD QaT Qb3 QeI Qat Qa9 Qmv Qb1Z QaM Qf0 QcH QAw.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QaH.
Import QiB Qdg QHK QyN QaMx QQ Qdx QaR QkY Qau QfO Qht Qac Qah QZJ Qb12 Qbo QhA QJ QaQ QN QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qap QG Qlc QcK QY Qad Qae.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QT QN Qgk QaG QaH QJ QY Qa3 QaP Qab QU.
Import Qap Qac FrameIterationWork Qaj.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QQ QbCl QbCq QbCu QbCt QfW.
Import HostMemory.
Import QbD0 Qqf QbD6 Qarr Qee.
Import SiteTracker.
Import QbDC Qa3 Qbo Qf0 QaM Qr7.
Import Qe0.
Import ProtectedGlobal Qjy.
Import Ql5 QbX Qqb.
Import QkY Qht Qa7 QgI.
Import QYL QKD QVk Qmv QaR Qaj QiF Qef Qnj Qha QgV Qkb QiP Q7E Qap.
Import QdO QY Qaz Qas Qab QU Qac QaQ Qr5 Qbe QcH Qb3D.
Import Qhl.
Import Qa9 QaD Qat QaT Qan Qah QQ Qai Qae Qad Qau QT Qa6 Qc1 QJ QN QG.
Import Ast HostMemory.
Import Qa2 Qpy.
Import QMs QKr Qb3 QaG Qae2.
Import Qhl.
Import Qaz.
Import QaR QaD Qat Qa9.
Import QaT Qa6 QeI Qc1.
Import Qby.
Import QbF.
Import Qdg QaH.
Import Qaj.
Import QgM QaM Qwt QG Qah.
Import ProtectedGlobal.
Import QY Qan Qdc Qlc QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qad Qbe QU Qap Qau Qa7 QN QT QnC QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QV0.
Import Qmv Qjy.
Import QEx.
Import QR7.
Import Qwz.
Import Q1E QfW Ql5.
Import Q4b.
Import QmD QQi.
Import Qe0 Q0m.
Import QbFQ.
Import QPP QQh Qow Quj QCu Qcs.
Import QVW.
Import Qkz.
Import Qa9G QF7 Qa3C.
Import QPT.
Import QeG.
Import Qarr QbCl QbD0 Qr7 QbDl Qqb.
Import QbDp QXc.
Import Q4G.
Import QP5 QnC.
Import QE1 QtL.
Import Qby Qadc QwK Qvj Qgp QbCT.
Import QbDO QbCW Qfp Qkh QaR Qbu.
Import QfF Qg2 Qil QiK Qar5.
Import Qbo QjF QBh Qj5 QaX QbY QfS QaE Qa9 QcH Qa2 Qpy QMs.
Import QKr.
Import Q1c.
Import FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QkO QtK QmZ Qap.
Import MessageFields.
Import QIY.
Import Qab.
Import Qa7 QbM QSF.
Import QbF Qbp QbAR QoL QaD QaT Qat Qau Qb3 QaG Qaz Qhl QR6 Q7E QeI Qbe.
Import QH5 ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qagw.
Import QbKk Qdg QiZ Qgk.
Import Qdx Qaj QaCs QbX Qdc QaH Qa6.
Import Qac Qan QhI QaM QiB QT QU Qlc QaMx Qah QaQ QQ QZJ Qc1 Qai QarB QgV QJ QY QN Qae QG Qad QbKm.
Import Qap Q9K QaD Qb3 Qas QaT Qau.
Import QhA.
Import Qdx Qab Qbo QQ QG Qac Qby Qae QcG QaR QU QN QT ProtectedGlobal QcK.
Import Qad QtK QEr QEM QJ QY Qjy Qaj Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcDh QbIs QXd QKD QVk Q7E Qas.
Import QhA Q8O Qaj QcDi QyN.
Import QfO Qht.
Import QpI SiteTracker.
Import QbK1.
Import ProtectedGlobal.
Import Qr7 Qbe QaQ Qat Qa9 Qmv QG QT QN QJ QY QQ Qap Qby Qab QU Qac Qad Qae.
Import Parameters.
Import QgV QcG QJs QxM Qby QfO QaR QaD Qas Qb3 Qac Qht QcDi QQ QG QY QaM QaX QaE Qqb Qr7 Qae.
Import QiN QbX Qdv.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import Q8O QyN Qan QG QeQ QiZ Qai Qdc QT QU QaM QQ Qac Qab QJ QY Qae Qad QN Qby.
Import QbK1 QcDg QcDh QcDu QVk QxM Q9N QcEd QcE8 QcEf QcF0.
Open Scope N_scope.
  Theorem YhkK input ctxt s0 k(head depth after edel:state 64 HostMemory.HostMemory)(child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64)st(bsF wsF nib jl initial:word 64)(lower:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yg9 head ->reached QG.entry_call start Yev st ->reached Yev st Yg9 head ->reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after child ->reached Ya4 depth Yg9 head ->panSem.code edel=Yi ->reached YcL edel Yg9 head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n wsF+640<=w2n bsF ->w2n nib+64<=w2n bsF ->w2n YG<=w2n bsF ->w2n bsF<=w2n Yy -> (forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bsF) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib)) -> (forall q u,reached Yg9 head q u ->YF u child) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->YH child ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+64<=w2n written ->owns jl YP ->w2n bs+80<=w2n jl ->w2n jl+YP<=w2n tx ->w2n jl+YP<=w2n arr+128 ->w2n jl+YP<=w2n written -> (forall hs,lreach Yg9 head Yjr hs ->forall p u,reached Yjr hs p u ->YbC u jl) ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->w2n fence<=w2n written ->Yn head initial ->w2n initial<=w2n Yy ->let watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w in(forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->let J:=fun u:state 64 HostMemory.HostMemory=>(Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,watch a ->memory u a=memory head a) /\ Yv3 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Ydl u tx in forall s o t,lreach Yg9 head Y4p s ->evaluate(Y4p,s)=(o,t) ->YaX o ->lower<=clock t ->J s ->J t.
Proof.
intros D start Rhead Visit RtH AtD Eqd Lay RDH Cdel RdelH U P RoomW RoomN Sp BsH Keys ActAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames W S Dist FWs Init InitCap watch Outside J s o t Lex Run Flow Cut Js.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ Lex)as Rsite.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rhead Rsite))as Ms.
destruct selection_shapes as(_&_&_&_&Shape&_).
assert(Rtest:reached Yg9 head YFl s).
{ pose proof Rsite as R1;rewrite Shape in R1;exact(reached_child _ _ _ _ _ _ R1(QJ.seq_left_run _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Rhead Rtest)as Rsel.
pose proof(reached_trans _ _ _ _ _ _ RtH Rtest)as Rtl.
pose proof(reached_trans _ _ _ _ _ _ RDH Rtest)as RD.
assert(EvAll:forall q u,reached YFl s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child))by(intros q u Rq;exact(ActAll q u(reached_trans _ _ _ _ _ _ Rtest Rq))).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhit _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre Ord Eq Dm Bm(conj Jx Rx))). }
assert(Flow0:forall o0 m,evaluate(YFl,s)=(o0,m) ->YaX o0 ->lower<=clock m ->J m).
{ intros o0 m Sel Fl Lo.
exact(Yhjk input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW o0 Sel Fl Lo Js). }
refine(YhiM s t o J lower Ms SameJ _ _ _ Run Flow Cut Js).
- intros r m Sel Fl Lo _;exact(Flow0 _ m Sel Fl Lo).
- intros m Sel Lo _;exact(Flow0 None m Sel Logic.I Lo).
- intros m key r last Sel K Nz _ RunB FlB CutB.
pose proof(evaluate_clock _ _ _ _ RunB)as Cm;change(clock last<=clock m)in Cm.
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
pose proof(YhiJ head s(proj1 Mh)Lex)as Zero.
pose proof Js as((LayS&RestS) &PLs).
pose proof(Yhia written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s m key Ms LayS Zero Sel K Nz)as LayK.
pose proof(conj(conj LayK RestS)PLs)as JsK.
destruct(Yhjn input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib key lower D Rsel Visit Rtl AtD Eqd Lay RD U P RoomW RoomN Sp BsH Keys EvAll Sub Fr BsO TxO Own Pre BsA ArrF BsW Ord OwnKb KLo KHi KeyArr KW Zero Sel ltac:(lia)K Nz JsK)as(Jm&KRm&Fit&Words).
assert(BsEq:bsF=bs).
{ pose proof Js as((_& (Sc&_) &_&_) &_);pose proof(proj1 Sc)as(h1&_&_&_&_&_&_&_&_&_&_&_&Gbs&_).
pose proof(proj1(Keys _ _ Rtl))as Kb0;rewrite Gbs in Kb0;injection Kb0 as E0;exact(eq_sym E0). }
subst bsF.
assert(Guard:eval m YflB=Some(ValWord(n2w 1))).
{ rewrite(YhiK m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof Lex as P0;rewrite Shape in P0.
pose proof(lrs _ _ _ _ _ _ P0(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(LexB:lreach Yg9 head Yjr m)by exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
pose proof(Y8 _ _ _ _ LexB)as RB.
assert(QK:forall x,YcI key 20 x ->exists b len,(fun b0 len0=>b0=key/\len0=24)b len/\YD b len x)by(intros x W0;exists key,24;split;[split;reflexivity|exact(Words x W0)]).
destruct(YhkJ input ctxt s0 k head m edel head depth after last child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key/\len=24)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bs nib key jl initial lower r D AtD Eqd Lay(reached_trans _ _ _ _ _ _ RDH RB)(reached_trans _ _ _ _ _ _ RtH RB)Visit Cdel(reached_trans _ _ _ _ _ _ RdelH RB)U P RoomN Sp(fun p0 u0 R=>conj(proj1(Keys p0 u0 R))(proj2(proj2(Keys p0 u0 R))))BsH K Fit QK Sub Fr Own Pre BsA ArrF BsW Ord Sp(fun p0 u0 R=>proj1(Keys p0 u0 R))OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl(JNames m LexB) (fun p0 u0 R=>ActAll p0 u0(reached_trans _ _ _ _ _ _ RB R))Rhead W S Dist FWs LexB Init InitCap Outside RunB FlB CutB(conj Jm KRm))as(((LayL&RestL) &PLl) &_).
exact(conj(conj(YfpL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ LayL)RestL)PLl).
Qed.
End QcF1.
Module QcF2.
Import QZ.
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
Import QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qdx.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QZ QT Qap Qna QJ Qab Qil QiK QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QbF QJ QZ Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QT QVF Qap QZ Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QaQ Qap QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qkz Qa3 QeG Q4J.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QT QJ QZ Qab QHK QyN.
Import Q8y FrameIterationWork QeG Qgp QaH Qap.
Import Relations.
Import Qbp Qa3 FrameIterationWork QeG Qa2 QZ QaP QaH.
Import panSem.
Import Qbu Qap QZ Qa2 Qab.
Import lemmas.
Import QT QaZ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT QZ Qap Qa2 Qpy Qa7 QaZ QJ Qae.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qbp.
Import finite_map alist.
Import QT QJ QPP QQh Qow Quj QbX QZ Qap QCu Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QZ QaP Qf0.
Import Qa2 Qgp.
Import ProtectedGlobal.
Import Qlc QiZ QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import QaZ Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qbp Qow QaX QgV QIY.
Import Q4G.
Import QAw.
Import FrameIterationWork QeG.
Import Qww.
Import ProtectedGlobal.
Import QaH QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qae Qbe Qap QZ Qa7 QT QnC QaZ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import QaZ Qvj Qbp QbF.
Import Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA QbX Qbe Qhl.
Import Qas.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QaX Qae QaT QZ QhI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qha QgV Qkb QiP QaT.
Import QaM Qab QbF.
Import QaH Qae Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import QaZ QPT.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QZ Qap Qa7 Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5.
Import QhI QfS.
Import Qpy QMs.
Import QR6 Qvj.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import QbY.
Import QbM.
Import Qt5.
Import QiP.
Import Qhl.
Import Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM.
Import Qr7 QeG Qww Qa3.
Import QKL QNI.
Import QiB Qb1H QcD7.
Import Qad7.
Import QaN5 Q0u QzZ.
Import QAi QQt QRa QcG QbKo QkY Qgk Qby QaH QfF QS7 QZJ.
Import Qdx QcK.
Import QaT.
Import QyN QbF.
Import QaX Qa2 Qa7 QJZ.
Import QhA ProtectedGlobal.
Import QbX QHK QbLt.
Import QpI SiteTracker.
Import Qbe Qas QVk Q8O Qjy Qwr Qap QCB Qb1K Qb1M Qb1Z Qdc QaM QaZ Qh5 Qmv.
Import QdO Qat Qa9 Qae QJ QZ Qab QT QaQ.
Import QlO.
Import pan_commonProps.
Import Qas QfS QiN QlO.
Import Q0l.
Import QkY QcK Qb12 Qb3z QaM.
Import ProtectedGlobal.
Import Qbe Qr7 QaQ Qha.
Import Qas5.
Import Qatg QdO QCf.
Import QaT.
Import QVk QyN QnC Qb1Z Qmv Qat Qa9 QbJX Qab QHK QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef.
Import QT QJ SiteTracker Qae QZ.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qdc Qdx QpI QbKB QEM.
Import QbKT QbKI QbKK QbEv QbFE Qjy Q8O.
Import QVk QyN Qdc Qas.
Import QsI Qe0 SiteTracker.
Import QpI Q0l QaT Qat Qa9 Qmv Qb1Z QaM Qf0 QaMx Qdx QkY QZJ Qab Qb12 QhA QJ QaQ QT.
Import ProtectedGlobal.
Import QaZ Qap QZ Qlc QcK Qae.
Import HostMemory.
Import QbDC Qa3 QaZ QgI Qf0 Qr7.
Import Qe0.
Import Qjy.
Import Ql5 Qqb.
Import QkY QVk Qmv Qap.
Import QdO QaT Qat Qas Qab Qa9 Qr5 Qb3D.
Import Qbe.
Import ProtectedGlobal.
Import Q8O.
Import SiteTracker QyN.
Import Qlc QiZ Qgk.
Import Qdx QaCs QiB QbX QZ Qdc QaH QT QhI QaM QaMx QaQ QZJ QarB QgV QJ Qae.
Import Qap Q9K Qas QaT.
Import QhA.
Import Qdx Qab Qby Qae QcG QT ProtectedGlobal QcK.
Import QtK QEr QEM QJ QZ Qjy QaZ Qmv.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIs.
Import QhA Q8O QcDi QyN.
Import SiteTracker.
Import ProtectedGlobal.
Import Qr7 Qbe QaQ Qat Qa9 Qmv QT QJ Qap Qby Qab QZ Qae.
Import Parameters.
Import QgV QcG QJs Qby Qas QcDi QT QZ QJ Qab QaM QaX Qqb Qr7 Qae.
Import QiN QbX.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import Qdx.
Import list rich_list.
Import Qk2 QbX QEr.
Import Q8O QyN QeQ QiZ Qdc QT QaM Qab QJ Qae Qby.
Import FunctionalExtensionality PropExtensionality.
Import QkY QzZ QfF QaH QbX Qap Qgk Qbe QaZ QVk.
Import QT QJ QcG QaQ.
Import QaT Qat Qby Qae QZ Qab.
Import Q9N.
Open Scope N_scope.
  Lemma YhkL {F}(s t:state 64 F)tx:Ydl s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Ydl t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yn;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yl;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
  End QcF2.
Module Q2g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QaH Qag Qj1 Qai Qof QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qae Qad Qah QU Q9x QqE QaX Qa5 Qkf Qvl Qg6 Qd7 QY QbB Qzr Qxu QIT Qmv Qb3 Qb5 Qb3m QER QZ6 QfO Qht QaD QhN Qas Qby Qbk Qbb QaT QcDC QtS QbIj.
Import panSem.
Import QaT Qat Qby Qae QU Qab.
Import finite_map alist.
Import QN QT QJ Qaf QaH QG Qaj.
Import asm.
Import Qaf QU QiB QgE QaM Qa5 Qd7 QaX Qa2 Qa7 Qg6 Qad Qaj Qbe QQ QbB QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf Qvl Qag QJZ Qac QxM QER Qj1 QcDv Q9N QcDy Qat Qby Qmv Qgk.
Import QY Qbb Qbk QtS Qht QVk QyN SiteTracker.
Import Qxu Qd7 Qg6 Qa5 QaX QzZ QbKo Qap QcDC QfO Qg7 Qof Qas QcDz QcDF Q2K QaE.
Open Scope N_scope.
  Definition YhkM {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc -> (exists bo arr pl rows n bs c protected,YQi start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbO sc msg 152/\YbO sc msg 160).
Lemma YhkN {F}(start:state 64 F)lower:YhkM start lower ->Yhho start lower.
Proof.
intros Pk sc R T;destruct(proj1(Pk sc R T))as(bo&arr&pl&rows&n&bs&c&pr&Cat&BsA&_).
exists bo,arr,pl,rows,n,bs,c,pr;exact(conj Cat BsA).
Qed.
Lemma YhkO {F}(start:state 64 F)lower:YhkM start lower ->Yhhf start lower.
Proof. intros Pk sc msg R T M;exact(proj2(Pk sc R T)msg M). Qed.
  Definition YhkP {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\storage_before s tx fence/\Ydl s tx/\w2n log+YP<=w2n arr+128.
Theorem YhkQ {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 -> (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) ->YhkP o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA JB.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&Jsc&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&Cold&StB);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YCm k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid Yd9 top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(YenC sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
assert(Jo:FLOOKUP(globals o)(strlit "journal")=Some(ValWord log)).
{ rewrite Go,(YCm _ journal_alloc_key e mid Yd9 top fp sp C Ptr Ord Pre),Ge;exact Jsc. }
assert(So:storage_before o tx fence).
{ apply(YFx sc o tx fence StB).
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- apply Keys;cbn;auto.
- intros a Lo Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
assert(Rsc:Ydl sc tx)by exact(Yhif sc bs tx fence top Cold H ltac:(lia)).
assert(Ro2:Ydl o tx).
{ apply(YHz sc o tx top stop Rsc H).
- unfold Yn;rewrite Go;exact(proj1 New).
- pose proof(proj1(proj2 OrdNew));lia.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- lia.
- intros a Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact(conj ArrF(conj Jo(conj So(conj Ro2(JB log Jsc)))))]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Theorem YhkR input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->YhkP o msg ->YhkP(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF&Jo&So&Ro2&JBo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&BsTx0&TxF0&FM0&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yao _ _ opening_heap_table(Yf3,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:Yfgz o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeEe key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yao key _ C(Yf3,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YIH o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
pose proof(Yao _ _ opening_journal_table(Yf3,set_locals ls(dec_clock o))(proj1 Mo)opening_journal_check _ t Run)as Jt.
assert(Jp:FLOOKUP(globals prep)(strlit "journal")=Some(ValWord log))by(change(FLOOKUP(globals t)(strlit "journal")=Some(ValWord log));rewrite Jt;exact Jo).
assert(Sp:storage_before prep tx fence).
{ apply(YFx o prep tx fence So).
- exact Dom.
- change(FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals o)(strlit "ts"));apply Names;cbn;auto.
- intros a Lo Hi;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
assert(Rp:Ydl prep tx).
{ apply(YHz o prep tx h h Ro2 Ptr Ht(N.le_refl _)Dom Byte);[lia|].
intros a Ha;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns.
exact(conj S(conj I(conj Low(conj Room(conj Regions(conj Packet(conj BsA(conj ArrF(conj Jp(conj Sp(conj Rp JBo))))))))))).
Qed.
End Q2g.
Module QcF3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QaH Qai QgE QJ QG Qaj QQ QT QfF QbX Qah QU QaT Qat Qby Qmv Qgk Qdg QaI QaG.
Import QVk QyN SiteTracker Qaq.
Import Qaw Qxu Qd7 Qg6 Qa5 QaX QzZ QbKo Qap Qas QZ.
Import ffi.
Import Qaw QaH Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qaj Qdx QaI QbK QU.
Import Qng QaG SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QZ QT Qap Qai Qna QJ Qab QG Qdg Qil QiK QQ Qah Qaq QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbF Qai Qaq QJ QbK QG QZ Qap QaG QjF QcK Qaj.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7 Qaw.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF QaG QQ Qdx QbK Qaj QG QJ QT Qaq QVF Qap QZ Q8R QmV QbR5 QQi.
Import list.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qgk.
Import QbF.
Import QT QU QaQ Qap QaG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QZ QbK Qaq Qaj Qa7 QEx Qvj QwK Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaw QaP Qah Qkz Qa3 QeG QaI QAa Q4J Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qj5 Qgr QmN.
Import Q17 Qgk Q0u QcK QG QQ QT QJ Qaw Qah QU QZ Qab QHK QyN Qaq Qai Qdg.
Import QaG Qaj Q8y FrameIterationWork QeG Qgp QaH Qap.
Import Relations.
Import Qbp Qai QaI Qa3 FrameIterationWork QU QaG QeG Qa2 QZ QaP QaH.
Import panSem.
Import Qbu Qap QZ Qa2 Qab.
Import lemmas.
Import QT QU QQ QdH.
Import asm.
Import QoT Qa7 QmZ.
Import QZ QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW QaG.
Import FrameIterationWork.
Import QAJ.
Import Qai QT QU QQ QZ Qap Qa2 Qpy Qa7 Qa5 Qah QG QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM QKr Qaq QbK QCO.
Import Qbp.
Import finite_map alist.
Import QT QJ QU QPP QG QQh Qow Qaq Quj QbX QZ Qap QCu Qaj QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmN QG Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw QZ QaP Qf0.
Import Qa2 QgE Qgp.
Import Qaq Qdg ProtectedGlobal.
Import QaI Qlc QiZ QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM Qwt.
Import QCF Quj QAR Qa3 QCl QCy QDk.
Import QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj Qdg Qum QbM.
Import Qee QR7.
Import QV0 Qgp Qbu QBh.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QfW QXc.
Import BBCopy.
Import Qdx QpI QSu QyS Qb5y Q9X Q9y Qb5z Qb60 QDq.
Import Qcs Qjc QcG Q2V QcK Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QU QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import QbK Qaq.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM Qd7 QhA Qah QaI Qef Qai QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qaw QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX Qa5 QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz QgE Qa2 Qg6 Qxu QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qas Qhl.
Import QiN QTA QaT QjJ QRY QSu Qby.
Import QbM Qum.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt QbRO.
Import QRk.
Import Qef.
Import Q7l QbRy.
Import Qadj.
Import Qqb QaMp QCJ QzL.
Import Qdx QcK Qar1 Qx4.
Import QP2 SiteTracker QF4 Qe0 QtL QAJ.
Import Qat Qlc QhD QUo Qai Qbp Qd7 Qow QaX QaI QaG QgV QIY.
Import Q4G.
Import QAw.
Import FrameIterationWork QeG QgE.
Import Qww.
Import ProtectedGlobal.
Import Qaj QaH QG Qah QbK Qaq QE1 QaQ.
Import QEx QwK Qa3 Qgp Qvj Q8G QbX Qcs Qa2 Qkz Qbu Qaw QdH QmZ.
Import QaP Qf0 QpE QJ.
Import Qbe QU Qap QZ Qa7 QT QnC QQ Qab Q4b QP5.
Import SourceAllocation.
Import QV0.
Import Qg2 Qmv Qjy Qqb.
Import Qe0 Q0m.
Import QmZ QkO.
Import QaQ Qa7.
Import QCu MessageFields.
Import Qwz QiK Qil QjF QaG.
Import QE1 Q4b Qkh QR7 QwK.
Import QBh Qbu QmD QQi.
Import Qvj Qbp QbF.
Import QbK Qfp Qgp Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap QF7 Qa3C.
Import QbFQ QbM QSF.
Import QiP QhA Qg6 Qd7 QbX Qbe Qhl.
Import Qas.
Import Qai.
Import QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX Qa5 Qaq Qah QaT QG Qaw QZ QU Qaj QhI QaI QbY Qab Qat QfS Qa9 Qby.
Import Ast HostMemory.
Import QKr Qae2.
Import Qhl.
Import QnC Qat Qa9.
Import QaQ QiF Qef Qnj Qai Qha QgV Qkb QiP QaT QaYQ.
Import QG QaM Qab QbF.
Import Qdg QaH Qaj QaI Qaq Qdc Qlc QV0 Qby Qmv Qe0 Ql5 Qqb.
Import QBh.
Import Qaw Qah QPT QbK.
Import ProtectedGlobal.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QT QU QZ Qap QQ Qa7 QaG Qgp Qvj Qbe Qa2 Qarr QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qgr QmN.
Import Q1E.
Import QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb.
Import QbDp QXc.
Import QnC QmZ.
Import QiN.
Import QE1 QtL.
Import QiF.
Import QYL.
Import Qadc QwK Qgp QbCT.
Import QbDO Qfp Qkh Qbu.
Import Qil QiK Qar5.
Import QjF QBh Qj5.
Import QhI QfS.
Import Qpy QMs.
Import QR6 Qvj.
Import Q8O.
Import QgV QiZ.
Import QAR QaCv Qg2.
Import Qaci QKr.
Import ReachReturning Q1c.
Import QK4.
Import QgI QAw.
Import ReachKey.
Import Qlc QEr QaMx.
Import QAJ.
Import QbSU QCO.
Import QbSV Qbp QaP.
Import QbCQ QbCP Qcs.
Import QbCW QbCd.
Import BBCall QbCS.
Import Qdc QbY.
Import QbM.
Import Qt5.
Import QiP.
Import Qhl.
Import Qow QOD Qha Qef Qkb.
Import FrameIterationWork.
Import QUk QgM Qr7 QeG Qww Qa3.
Import QHK.
Import QKL QNI.
Import QiB QgE Qb1H QcD7.
Import Qad7.
Import QaN5 Q0u QaI QzZ QBz.
Import QAi QQt QRa Qaw QcG QbKo QkY Qas Qgk QaM Qdg QaH QfF Qah Qai ProtectedGlobal.
Import QhA QaG QS7 QZJ.
Import QbK Qdx QcK.
Import QpI SiteTracker.
Import Qa9 QG QJ QT QdO QaQ QyN Qa5 Qap Qmv QbF Q7E QcDI QaT Qat Qby QU Qab Qd7 QaX Qa2 Qa7 Qg6 Qaj Qbe QQ QbX QJZ Qaq QZ Q2g.
Open Scope N_scope.
  Theorem YhkS input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcT sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx w=Yx o ->reached YcT sc YhO e ->reached(Ysd(strlit "process_message"))w YaA p ->lower+1<=clock p ->YhkP p msg.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yas _ _ _ _ WP);pose proof(YPO _ _ _ _ _ Route);pose proof(Yas _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(proj1(Warm sc Rc Early))as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA&JB).
pose proof(YhkQ start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yaa _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA JB)as Scan.
pose proof(YhkR input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
exact ScanP.
Qed.
Definition YhkT(fname:mlstring)(start:state 64 HostMemory.HostMemory)lower:=forall p s child msg bs pl rows n bo arr tx log buf fence first,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->lower<=clock s ->YF p child ->YH child ->Yl p child 112=Word msg ->Yv3 p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child ->YhkP p msg ->Yhhi p msg ->forall en,reached preparation p Ya4 en ->Yx en=Yx p ->forall site args,YJ site fname args ->YcR Ya4 en(fun u=>Yv3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)site fname args.
End QcF3.
Module QcF4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QG QN QJ QaT Qat Qas Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5.
Import extra.
Import SiteTracker QbX Qb9.
Import QgG Qbd.
Local Definition price_site(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "check_transaction")|_=>false end.
Local Example admission_after_output:forallb(cut_entry YiI price_site YwV)(functions guestAst)=true/\ YfA YiI price_site YwV QG.entry_call=true/\ YfA YiI price_site YwV Ygv=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcF4.
Module QcF5.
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
Import Qagq QaB QT Qaaz QU QQ Qac QJ Qab Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qagr QdT Qbj QcL Qaa QbXq QC5.
Theorem YhkU {F} root(start b t:state 64 F)balance hp rv:mapped start ->reached root start(YgOU balance)b ->Yn b hp ->w2n hp<=w2n Yy ->YgOW b balance ->evaluate(YgOU balance,b)=(Some(panSem.Return rv),t) ->exists mid,reached root start Ywk mid/\evaluate(Ywk,mid)=(Some(panSem.Return rv),t) /\ YdUH b mid hp(Yac hp(n2w 56)) /\w2n hp+56<=w2n(Yac hp(n2w 56))<=w2n Yy/\ Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YaG _ _ b t rv(eq_refl:falls_through Y03=true)Run)as(u&Copy&Rest).
destruct(YdUJ b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(YaG _ _ u t rv(eq_refl:falls_through(YgOT balance)=true)Rest)as(mid&Put&Commit).
assert(Width:forall v,eval u(YgOS balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YFM]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgOV u _ _ v Ev);lia. }
set(off:=YgOR balance);assert(Small:off<=8)by(unfold off,YgOR;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;pose proof(w2n_lt Yy);lia).
destruct(YMV _ _ u mid None _ 32(Ybj u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yy);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeVJ u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QcF5.
Module QcF6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qab QU Qad Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QKy Qbk QT.
Import QaM QxE ProtectedGlobal Qak QFu.
Import QET Qh5 Qfv Qb30 Qbt.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qaaz QbXr QyJ Qby QXD Qb3N QcF5.
Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out(Ysh balance)s -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(Ysh balance)s Ywk mid/\ evaluate(Ywk,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcQ bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YD b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Ysh balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgOW b balance).
{ intros Bal x X;apply(YgOZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YhkU _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y3N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YelT bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcF6.
Module QcF7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qad Qae QbO Qc2 Qau.
Open Scope N_scope.
Import QcC Qat QbV Qa9 Qb5 Qe2 Qb3j QTm QdO QQ.
Import Parameters.
Import QK0.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:let builder:=BuilderKeyBuffer buf in mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log -> (forall nm,List.In nm[strlit "bs";strlit "ts";Yag false;strlit "bal_accounts"] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M(G&Ext&Xapart) (h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Align Span Before Past Aft Fl D B W Names.
destruct G as(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yn in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof(Names _(or_intror(or_intror(or_introl eq_refl))))as Name.
pose proof(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))as Accounts.
assert(Limit:w2n log+YP<=floor)by lia.
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YP).
{ left;unfold YbE;right;right;right;left;right;auto. }
assert(Bo:Ypp s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|lia]]. }
assert(Tf:Ypp s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Ydw s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YP base len Journal Seg)as Out.
unfold YD in Cell;unfold YU in Out;apply W;lia. }
destruct(YeAI s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
split.
{ split.
- exists next,old,fresh;split;[exact Ht|split;[exact Align|split;[lia|split;[lia|split;[lia|]]]]].
rewrite(Names _(or_introl eq_refl)),(Names _(or_intror(or_introl eq_refl))).
split;[exact Bs|split;[exact Ts|split;[exact Bt'|split;[exact Tt'|split;[exact Unique|split;[exact After|]]]]]].
intros base len Reg;specialize(Bounds base len Reg);lia.
- split.
+intros top P base len Reg;unfold Yn in P;rewrite Ht in P;injection P as<-;pose proof(Ext hp H base len Reg);lia.
+intros top xs ys P Bl Tr All;destruct(Yrs t next top bs tx _ _ old fresh xs ys _ _ Bt' Tt' After Bl Tr All)as(<- & <-).
exact(Xapart hp old fresh H Block Tx Gr). }
exists next,parts,records,zones;split.
- exact(Yen9 s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(Yrs s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yn in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(Yrs t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Ygu s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Ydw s hp r base len Ready Seg).
unfold YD in Cell;apply W;lia.
Qed.
End QcF7.
Module QcF8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN Qa0 Qae Qaa Qau QZ.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QcF7 QlH QLG QT Qe2 Qab QJ QU Qaz QaT Qac.
Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y2i(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code en fin false row tab key value rv Le Ce Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body)as(Lf&Cf&Keep).
split;[change(YcQ bs pl rows n bo arr tx log buf extra(Yj t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_&_&Hi);destruct W;lia|exact Away].
Qed.
End QcF8.
Module QcF9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QhX QaE QiN QbE Qa0 Qae Qaa QbO Qc2 Qau QZ.
Open Scope N_scope.
Import Qat QbV Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QcF7 QlH QLG QT Qe2 Qab QJ QU Qaz QaT Qac Qb31.
Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\Yl t storage 56=Yl s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y2i(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YcyX en fin rv(proj1(path_mapped _ _ _ _ M At))Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal(@globals _ _)Frame)).
rewrite Gf,(Names(strlit "journal")ltac:(cbv[Yys List.map List.In];tauto)), (Names(strlit "journal_cap")ltac:(cbv[Yys List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:Yl en tx 32=Word storage).
{ unfold Yl;rewrite Write;[exact Slot32| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YelR bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))as(Stable&Root).
change(Yl(Yj t)tx 32=Word storage/\Yl(Yj t)storage 56=Yl s storage 56).
rewrite Frame;split;[exact Stable|];change(Yl fin storage 56=Yl s storage 56);rewrite Root.
pose proof Layout as((h&os&fs&Hp&_&_&_&_&_&_&_&Trs&_&Group&_) &_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Trs InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl s tx 32=Word(Yo q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
pose proof(Ydw s hp q _ _ Ready Seg)as(_&LimitQ).
assert(Jr:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx log YP).
{ left;unfold YbE;right;right;right;left;right;auto. }
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold YU in Away.
unfold Yl;apply Write;rewrite Addr,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcF9.
Module QcFA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0 Qau QZ.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ Qaz QaT QcF8 QcF9 QEC Qa0 QaA.
Import extra.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YGm TransactionWrite expr out,s)=(None,t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ (forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\ Yl t storage 56=Yl s storage 56) /\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yo item)in*.
assert(Dst:eval s(YGo TransactionWrite)=Some(ValWord tab))by(exact(YEi s "ts" tx 16 tab Ts Slot)).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Lz&Cz&Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Jz&Capz&Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End QcFA.
Module QcFB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0 Qau QZ.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ QU Qaz QaT QEC QaB Qa0.
Import extra.
Import QcFA Q9g QbQJ Q3u Qdr Qab3 Qaj Qaaz QRR QaB QcL Qic.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl s tx 32=Word storage/\ YeB s storage.
Theorem ordinary_sender_commit(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\sender_commit_invariant v/\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,YeB,Yl,kept in*;rewrite Mem,Gl;auto 9. }
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd3R P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg2I P key Data _ _ s t val ret M(Build s M Inv ltac:(intros b len a X Y Z;reflexivity))Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold sender_commit_invariant,YeB;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y5g u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YSH u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma sender_commit_frame(u v:state 64 F):Yj v=Yj u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yj v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yj v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yj v))(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl(Yj v)tx 32=Word storage/\YeB(Yj v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Ywk,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(YaG _ _ s t ret(eq_refl:falls_through(YBA(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3X s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q(sender_commit_frame s en Entry Inv)A V Body)as(I&W).
pose proof(eq_trans(Ykz _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(Yj t)a=memory(Yj s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
End QcFB.
Module QcFC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qby QXD QcF6 QcFB QbYG QaE Qu4.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\ forall b len a,regions b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(YwG input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit)as(Ifin&W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]]. intros base len a R InWord Away;change(memory(Yj t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.
Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ forall b len a,regions b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv&_&_&W).
exact(conj Inv W).
Qed.
End QcFC.
Module QcFD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import Q8Z Q8d QaM ProtectedGlobal Qak QFu.
Import QkC Q9J QET Qh5 QqO Q9g Q65 Qbl Q8p QaU.
Import extra.
Import Q6A Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3K Qb34 QKG Qby QbYG QaE Qdr QcFC Qb3O QLV QrH QeS Qc0 QXD Qb3J QbXq.
Local Abbreviation cut:= (before_mark Yfk YqS).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YRz allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(Ysh balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=Ysh balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem ordinary_edits_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YBE _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAg _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YiH tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y63 Yfk YqS s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Ygi _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YjI _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(YelT bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrv;exact(YcrB cut s pair p Sp).
Qed.
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) ->inv s ->inv e/\ forall b len a,regions b len ->YD b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YD b len a ->w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.
Theorem ordinary_edits_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) -> (forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(intros b len[[_ Hi]|[-> ->]];lia)Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.
Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed(fun _=>True)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(auto)ltac:(auto)ltac:(auto)Init Logic.I)).
Qed.
End QcFD.
Module QcFE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qai QG QN QJ Qae QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qby QT.
Local Abbreviation account:= (Yh guestFn_get_account).
Import Qb30.
Definition YhkV(extra:word 64->N->Prop) (pl bo b:word 64) (len:N):=extra b len \/ (b=pl/\ len=64) \/ (b=bo/\ len=72).
Lemma YhkW {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcQ bs pl rows n bo arr tx log buf extra s ->YcQ bs pl rows n bo arr tx log buf(YhkV extra pl bo)s.
Proof.
intros(G&Ext&Apart);split;[exact G|split].
pose proof G as(h&_&_&Hp&_&_&_&_&_&_&_&_&_&_&Bound).
- intros hp Ptr b len[I|[[-> ->]|[-> ->]]];[exact(Ext hp Ptr b len I)| |];unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;apply Bound.
+left;right;left;auto.
+left;right;right;right;left;left;right;left;auto.
- intros h os fs H Bl Tr Gr item I b len c k[O|[[-> ->]|[-> ->]]]Seg.
+exact(Apart h os fs H Bl Tr Gr item I b len c k O Seg).
+exact(proj2(proj1 Gr item I)pl 64 c k(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Seg).
+apply(proj2(proj1 Gr item I)bo 72 c k);[left;right;right;right;left;left;right;left;auto|exact Seg].
Qed.
Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C(Fit&Cover)Name Run Cut.
pose proof(YhkW s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=YhkV extra pl bo)in*.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len[R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia]. }
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv D At Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_&_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yl;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcFE.
Module QcFF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qah QQ QG QN QJ Qaf QY QaT Qat Qau Qaz Qas Qaa QZ Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import Qby QT QcFE Q6A QbXv Qgn Qmf Qnx Qag QeI Qaw QyX.
Theorem YhkX {F}(s t:state 64 F)rv bs pl rows n bo arr tx log buf extra:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->extra(YE bs)64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n bo ->w2n(YE bs)+64<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) -> (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Proof.
intros M L Own Key PlFit KeyLow BoFit TxFit Run.
pose proof(YhkW s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=YhkV extra pl bo)in*.
destruct(YelP bs pl rows n bo arr tx log buf reg s t rv M Lh(or_introl Own)Key KeyLow TxFit Run)as(_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yl;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhkY input ctxt s0 k m s t rv pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m Ytc s ->Yis start pl ->evaluate(Ytc,s)=(Some(panSem.Return rv),t) ->forall a,w2n pl<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Path Digit Run a A.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgOh start m M(Yaa _ _ _ D)(YHD _ _ D)At)as(_&ws&Hp&W).
assert(Name:FLOOKUP(globals s)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ At) (eq_refl:keeps_key Yiu YNl(Ydv false)=true)Path));exact W. }
apply(YePI start s t ws rv M(reached_trans _ _ _ _ _ _ At Path)Name Run a).
specialize(Digit ws Hp);lia.
Qed.
End QcFF.
Module QcFG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 QQ QG QN QJ QY QaT Qat Qaz Qas Qaa QZ Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q65 Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QyX QbX Qb9.
Import Qb3K QcFF Qgn Qu4 Qr5 Qio.
Definition YVc {F}(s t:state 64 F)pl bo:= (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Lemma YhkZ {F}(s u v:state 64 F)pl bo:YVc s u pl bo ->YVc u v pl bo ->YVc s v pl bo.
Proof.
intros(P&B)(P' &B');split;intros off I;[exact(eq_trans(P' off I)(P off I))|exact(eq_trans(B' off I)(B off I))].
Qed.
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m checked_account_tail s ->Yis start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->YVc s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>YVc s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Code:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(Yo3 input ctxt s0 k out _ u D Out Visit)as(owner&Bs&Sk).
pose proof Lu as((_&_&_&_&_&_&_&_&B&_) &_);rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
apply(YhkZ s u v pl bo Wu).
exact(YhkX u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia)Key ltac:(lia)Cr). }
assert(Price:forall(u v:state 64 HostMemory.HostMemory)r,reached checked_account_tail s Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(YhkZ s u v pl bo Wu).
pose proof(YhkY input ctxt s0 k m u v r pl D At(reached_trans _ _ _ _ _ _ Path Visit)Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key D Out Site Floor Low Buf ltac:(lia)Tx Data Code Price Run(conj L(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_&_&W).
exact W.
Qed.
End QcFG.
Module QcFH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QY QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW QvK Qbd.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import Qc1 QkH Qjp QmA QEK Qb9 QnM QdZ.
Theorem Yhka input ctxt s0 k out p u pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out p u ->Ybe start pl ->exists nib,FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start At Later Order;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Reach)as(bs&nib&B&Nib&Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists nib;split.
- rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Reach)Stable Full));exact Nib.
- apply Order;exact(eq_trans(eq_sym(Y3s input ctxt s0 k st D Reach))Nib).
Qed.
End QcFH.
Module QcFI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Q2a Q9g Q65 QWQ Q8p Qb30 Qbt.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K QKG Qb3L QyJ.
Local Abbreviation mark:=(YfK "acct").
Definition second_account_site:=match first_before mark Yfk Yun with Some q=>q|None=>Skip end.
Import Qb3O Qb3N QXD Qdr QcFE QcFG QcFH QdZ.
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Yun p ->caller_path Yfk YeH e Yun p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->YiH tx storage p ->exists bound,reached Yun p YqS bound/\ caller_path Yfk YeH e YqS bound/\ Ya bound(strlit "sender")key/\YcQ bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage bound/\ (Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->YVc p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.Qb3O.shape_checks as(First&Pure&Slots&Shape).
destruct(YxQ mark Yfk _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(YdNa _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YSE Yfk YeH e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]YqS eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YGE input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbk.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(Ee:YiH tx storage en).
{ change(YiH tx storage s);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(Yhka input ctxt s0 k out _ en pl D Out Here Ord)as(nib2&N2&Nb).
rewrite Nib in N2;injection N2 as<-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nb Sp ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(YVc p z pl bo);apply(YhkZ p en z pl bo);[|exact Cells].
change(YVc p s pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.
End QcFI.
Module QcFJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO QQ QN QJ QbE Qa0 QaT Qat Qau Qaz Qas QZ Qab QU Qac Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa9.
Import Qauj Qr5 Qbe.
Import panLang.
Import QT QeO QcH.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q6A QXD Qb31 Qdr.
Section CodeStorage.
Variable storage:word 64.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yhkb(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->YiH tx storage s ->YiH tx storage t.
Proof.
intros M Layout Own Bound Addr Run(Sl&Rt).
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yj en));rewrite Entry;exact Layout).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,extra b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YD;rewrite(YoW addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(SlE:Yl en tx 32=Word storage)by(change(Yl(Yj en)tx 32=Word storage);rewrite Entry;exact Sl).
destruct(YelR bs pl rows n bo arr tx log buf extra en fin false row(Yo item)addr(n2w 1)rv Le Member Se Me T K V Fit Query Body storage SlE ltac:(discriminate))as(Sf&Root).
change(YiH tx storage(Yj t));rewrite Exit;split;[exact Sf|].
change(Yl fin storage 56=Word(n2w 0));rewrite Root;change(Yl(Yj en)storage 56=Word(n2w 0));rewrite Entry;exact Rt.
Qed.
Theorem Yhkc(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage t.
Proof.
intros M Layout Own Key Low Bound Run Above E.
destruct(YeBm s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory t=memory s);exact E.
- pose proof(YelN s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof Layout as((hp&_&_&H&_) &_).
pose proof(YelS bs pl rows n bo arr tx log buf storage extra s u hp(w2n tx)Layout H(N.le_refl _)Above E(fun x Lo _=>Around x(or_intror(ltac:(lia):w2n addr+52<=w2n x))))as Eu.
pose proof(Yhkb u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Eu)as Em.
unfold YiH,YeB,Yl;rewrite(f_equal fst Final:memory t=memory mid);exact Em.
Qed.
End CodeStorage.
End QcFJ.
Module QcFK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv Qb30 QS3 Qbt Qji QaU.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb39 Qb3K QXD Qb3N QcFJ Qio Qr5 Qb3J Qdr Qu4 Qb9.
Local Example first_check_lookup:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->YcQ bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YelJ input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:YiH tx storage en).
{ change(YiH tx storage seen);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory seen=memory s);exact Empty. }
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia)ltac:(lia)Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->YiH tx storage u ->YiH tx storage v).
{ intros u v Mem E;unfold YiH,YeB,Yl;rewrite Mem;exact E. }
assert(CodeWatch:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->YiH tx storage u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->YiH tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(Yo3 input ctxt s0 k out _ u D Out Visit)as(block&Global&Key).
pose proof Lu as((_&_&_&_&_&_&_&_&BlockName&_) &_);rewrite BlockName in Global;injection Global as<-.
pose proof(YwG input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
exact(Yhkc storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own Key ltac:(lia)ltac:(lia)CodeRun Above Eu). }
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->YiH tx storage u ->YiH tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h&_&_&H&_) &_).
exact(YelT bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia)Above Eu(fun a L _=>High a L)). }
destruct(ordinary_admission_suffix_observed(YiH tx storage)input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)ltac:(lia)Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest(conj Lm(conj Cq Em)))as(Lt&Ct&Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(YiH tx storage(Yj t));rewrite Frame;exact Et.
Qed.
End QcFK.
Module QcFL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv Qb30 Qbt Qji QaU.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Import Qb39 Qb3K Qr5 Qb3J Qb9.
Local Example first_check_lookup:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example first_check_prefix:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcFE QcFG QcFH QdZ Qgn.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m check s ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->YVc s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yhka input ctxt s0 k out _ seen pl D Out(reached_trans _ _ _ _ _ _ Site Seen)NOrder)as(nib&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo Sponge ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)AtM(reached_trans _ _ _ _ _ _ FromM Next)Digit Pl Bo ltac:(lia)Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(YVc s(Yj t)pl bo);rewrite Frame.
apply(YhkZ s q last pl bo);[|exact Tail].
change(YVc s mid pl bo).
apply(YhkZ s en mid pl bo);[|exact Head].
change(YVc s seen pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End QcFL.
Module QcFM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qai QG QN QJ QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qby QXD QcFC QcFE QcFG QcFH QdZ.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YVc s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(YhkW s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=YhkV regions pl bo)in*.
assert(Qh:query_owned reg key).
{ destruct Q as(F&Cover);split;[exact F|intros a W;destruct(Cover a W)as(b&len&R&In);exists b,len;exact(conj(or_introl R)In)]. }
assert(EF:forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros en nib At Nib NB b len R;destruct(Yhka input ctxt s0 k out _ en pl D Out At NOrder)as(other&Name&Bound).
rewrite Nib in Name;injection Name as<-. destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia. }
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg D U P Out Price Site Bo Journal EF ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)as(_&LogStart&LogEnd&W).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold Yl;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcFM.
Module QcFN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qai QG QN QJ QY QaT Qat Qaz Qas Qaa QZ Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Qbl Q8p.
Import extra.
Import SiteTracker QyX QbX Qb9.
Import Qb34 QKG Qby Qb3O QXD QbXq.
Local Abbreviation cut:= (before_mark Yfk YqS).
Import QcFD QcFM QcFG QcFF Qgn QdZ.
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m Ygv price ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->YVc s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>YVc s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)]. }
assert(Edit:forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name(L&Scan&Empty)Exec Time W.
apply(YhkZ s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time). }
assert(Blob:forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->watch u ->watch v).
{ intros u v r R Exec W;apply(YhkZ s u v pl bo W).
pose proof(YhkY input ctxt s0 k m u v r pl D AtM(reached_trans _ _ _ _ _ _ FromM R)Digit Exec)as Keep.
destruct Init as(((hp&_&_&H&_&_&_&_&_&_&_&_&_&_&Bnd) &_) &_).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End QcFN.
Module QcFO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qaz Qas Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q65 Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K Qb34 QKG.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb3L QcFD QcFI QcFK QXD QbYG QcFG QcFL QcFN QdZ Qgn.
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path Yfk YeH e Ygv p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e/\ (forall m,reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m Ygv p ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->YVc p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep).
destruct(YSE Yfk YeH e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaer Yun eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yal p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb3L.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb3L.YemB p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Ygv p Yun bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut SB ltac:(lia)ltac:(lia)Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)as(q&Seen&Way&Send&Lq&Cq&Eq&QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y0v start p lower bo M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached Ygv p check en)by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value D U P Out Here Run ltac:(lia)Rm(reached_trans _ _ _ _ _ _ From AtEn)Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(YhkZ p q e pl bo).
+apply(YhkZ p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
Qed.
End QcFO.
Module QcFP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qe2 Qai QQ QG QN QJ Qae Qa0 QaT Qat Qas Qcx Qaa QZ Qab Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn QT.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QUt.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 QqO Q2a Qei Qdr Qc4.
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ exists storage,Yl alloc tx 32=Word storage/\ YeB alloc storage/\ w2n tx+72<=w2n storage/\ forall hp,Yn m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
destruct(YPJ start pre m M B Site Fresh)as(base&h&Low&Step&Ts&Hp&Al&Size&Tables).
pose proof Group as(_&_&_&_&_&_&_&_&_&T&_);rewrite T in Ts;injection Ts as<-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(YcRs _ _ _ _ _ row I Tables)as(storage&stop&After& ((_&Sl) &Room&ks&ns&ord&half&Layout&Head&Root&Rest) &End).
rewrite Step in After. exists storage;unfold YeB,Yl.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold Yn in H;rewrite Hp in H;injection H as<-;lia].
Qed.
End QcFP.
Module Q9O.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qae QbV QbE Qa0 QaT Qat Qas Qcx Qaa QZ Qab QU Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 QqO Q2a Q65.
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import Q8p QcFP Qdr Qc4.
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->exists key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ YcQ bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ Yl p tx 32=Word storage/\YeB p storage/\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Hp&Sender&Transfer).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M(Yaa _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)as(G&C&storage&Sl&Rt&Order&_).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h&sk&hdr&tab&_&_&_&Ord&_) &_);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit&Q&L&Sc&Words).
destruct G as(h&os&fs&H&Al&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&Uq&Gr&B).
unfold Yn in H;rewrite Hp in H;injection H as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl alloc tx 32=Word(Yo q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydw alloc key q(Yo q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Bound).
rewrite<-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _(conj _ Order))))))).
- unfold Yl;rewrite Words;[exact Sl|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
- unfold YeB,Yl;rewrite Words;[exact Rt|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
Qed.
End Q9O.
Module QcFQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO QN QJ QaT Qat Qas Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QWQ.
Import extra.
Import SiteTracker QbX.
Import QKG QET Qh5 QcFG Qr5.
Lemma Yhkd {F}(s t:state 64 F)bs pl rows n bo arr cells c:YlW bo arr pl rows n bs cells s ->YlW bo arr pl rows n bs cells t ->cells c ->YVc s t pl bo.
Proof.
intros((h&sk&block&tab&_&_&_&_& (_&_&_&Fields) &_) &Cats) ((h' &sk' &block' &tab' &_&_&_&_& (_&_&_&Fields') &_) &Cats')I.
destruct(Cats c I)as((_&_&_&_&_&H48&H56) &_).
destruct(Cats' c I)as((_&_&_&_&_&H48' &H56') &_).
split;intros off E;cbn[List.In]in E;destruct E as[<-|[<-|[]]].
- exact(eq_trans H48'(eq_sym H48)).
- exact(eq_trans H56'(eq_sym H56)).
- exact(eq_trans(proj2(proj2(Fields' 56 arr(or_introl eq_refl))))(eq_sym(proj2(proj2(Fields 56 arr(or_introl eq_refl)))))).
- exact(eq_trans(proj2(proj2(Fields' 64(n2w 0)(or_intror(or_introl eq_refl)))))(eq_sym(proj2(proj2(Fields 64(n2w 0)(or_intror(or_introl eq_refl))))))).
Qed.
Import QWQ.
Local Example admission_sender_local:spine_slot Yfk(strlit "sender")Ygv=true.
Proof. vm_compute;reflexivity. Qed.
End QcFQ.
Module QcFR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qe2 QQ QN QJ QaT Qat Qaz Qas Qcx QZ Qab Qac Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 QeP QoV.
Import extra.
Import SiteTracker QbX.
Import QgG Qcb Qag QeA Qa6 QET Qh5 QawI QXg QeP QcM Qcd Qbz QaE Qev Qt5.
Theorem Yhke {F}(pre e:state 64 F)p bs pl rows n bo arr tx log buf c dir floor:mapped pre ->reached Yae pre p e ->installed_key_address e ->YLu pre bo arr(n2w 0) ->YbR pre bo arr pl rows n bs c ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor -> (forall off,List.In off[48;56] ->Yl e pl off=Yl pre pl off) -> (forall off,List.In off[56;64] ->Yl e bo off=Yl pre bo off) ->YLu e bo arr(n2w 0) /\YbR e bo arr pl rows n bs c.
Proof.
intros M Path(owner&Owner&Key)Out(Payload& (idx&Journal) &Ix&h0&d0&parts&records&zones&buf0&floor0&_&_&_&_&_&KeyEnd&_)J Buf Al Lo Hi Floor Group Scan PlCells BoCells.
destruct Payload as(B0&PlLow&PlHigh&RowsLow&RowsHigh&P48&P56).
pose proof Group as(h&os&fs&Hp&_&Limit&_&TxFit&Bs&_);rewrite Bs in Owner;injection Owner as<-.
destruct Journal as(hp&sk&actual&block&old&_&K0&J0&Cap0&Low&Before&End&Gap&_&Bl).
rewrite J in J0;injection J0 as<-.
destruct Bl as(Bb&_&Sponge&_&_&Sep&_);rewrite B0 in Bb;injection Bb as<-.
destruct initialized_tail_checked as(_&_&_&_&_&SkClosed&_).
assert(Ksame:FLOOKUP(globals e)sk_key=FLOOKUP(globals pre)sk_key)by(exact(proj2(Yaf _ _ SkClosed _ _ _ _(proj1 M)(eq_refl:keeps_key sk_key YdE Yae=true)Path))).
rewrite Key,K0 in Ksame;injection Ksame as<-.
destruct journal_globals_fixed as((_&Jclosed) & (_&Cclosed)).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yaf _ _ Jclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal")YdE Yae=true)Path));exact J).
assert(Ce:FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ Cclosed _ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "journal_cap")YdE Yae=true)Path));exact Cap0).
assert(Be:FLOOKUP(globals e)(strlit "bal_key_buf")=Some(ValWord buf))by(change(FLOOKUP(globals e)Ybm=Some(ValWord buf));rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _(proj1 M)(eq_refl:keeps_key Ybm Yht Yae=true)Path));exact Buf).
destruct Out as(_hp&_sk&_block&_tab&_&_&_&_& (Bo&BoFit&_&Fields) &_).
assert(Fe:YpS e bo(w2n arr+128)[(56,arr);(64,n2w 0)]).
{ split;[rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M)(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)Path));exact Bo|].
split;[exact BoFit|split;[exists h;exact(conj Hp(conj(ltac:(lia):w2n arr+128<=w2n h)Limit))|]].
intros off v I;destruct(Fields off v I)as(Small&Dom&Sl);split;[exact Small|split].
- rewrite(proj2(path_mapped _ _ _ _ M Path)),<-(proj2 M);exact Dom.
- rewrite BoCells;[exact Sl|destruct I as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto]. }
destruct(YeFV e bs pl rows n bo arr tx log buf h Group Hp Sponge Sep)as(tab&R).
assert(JournalE:YE9 e bo arr(n2w 0)).
{ exists h,(YE bs),log,bs,tab;exact(conj Hp(conj Key(conj Je(conj Ce(conj Low(conj Before(conj End(conj Gap(conj Fe R))))))))). }
split;[exact(Ycxt _ _ _ _ JournalE)|].
unshelve refine(YeFX e bs pl rows n bo arr tx log buf c dir floor Group Scan _(ex_intro _ _ JournalE)Je Be Al Lo Hi Floor KeyEnd).
exact(conj Bs(conj PlLow(conj PlHigh(conj RowsLow(conj RowsHigh(conj(eq_trans(PlCells 48(or_introl eq_refl))P48) (eq_trans(PlCells 56(or_intror(or_introl eq_refl)))P56))))))).
Qed.
End QcFR.
Module QcFS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab Qh5 Qas QaM QET QvP.
Section EnvironmentStage.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YlW bo arr pl rows n bs cells).
End EnvironmentStage.
End QcFS.
Module QcFT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QT.
Open Scope N_scope.
Import Qau Qcb.
Import Qh5.
Import Qa9 Qat Qqm QbO QaT Q3p QCB Qb2e QXg.
Theorem Yhkf {F}(s:state 64 F)bs pl rows n bo arr c:YbR s bo arr pl rows n bs c ->YekQ s bs(w2n bs+80).
Proof.
intros(_&_& (hp&log&buf&items&idx&_&_&_&_&_&_&Repr&Gr&_) &_)row tab I Slot.
destruct(YeFU s bs _ _ row Repr I)as(item&Member& (_&Eq) &_).
rewrite Slot in Eq;injection Eq as ->.
destruct(proj1 Gr item Member)as((Base&_) &Apart).
assert(Sep:YU(n2w 88)(w2n bs+80-88)(Yo item)88).
{ apply Apart;[unfold YDn,YbE;do 5 right;auto|left;auto]. }
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
End QcFT.
Module QcFU.
Import Base Classical.
Import List.
Import ListNotations.
Import words.
Import panSem.
Import Qcb Qbm QSD QcFT Qb2e QqB QUW QcC Qat QbV Qbi QdY Qqm Qh5 Qae QJ Qan.
Open Scope N_scope.
Theorem Yhkg {F}(e site:state 64 F)bs pl rows n bo arr ws prop:YbR e bo arr pl rows n bs ws ->w2n YG<=w2n bs ->Yemt e site -> (forall h a,Yn e h ->w2n YG<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) ->YvE e bs prop ->YvE site bs prop.
Proof.
intros Cat Low((hp&top&He&Ht&Cap) &Reach&Dom&Byte&Globals)Words Sep.
pose proof(Yhkf e bs pl rows n bo arr ws Cat)as Floor.
destruct Cat as(_&_& (h&log&buf&items&r&Ptr&_&_&_&_&_&Bind&Group&_&Bounds&_) &_).
unfold Yn in Ptr,He;rewrite He in Ptr;injection Ptr as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(Bt:List.Forall2(YaU site bs)(block_rows++[YaL])items).
{ refine(ProofBatch0075.QUW.YeeH e site bs hp items ltac:(lia)Dom _ Bind).
intros a[Lo Hi];apply(Words hp a He);lia. }
assert(G:Yeq site hp(YDn bs pl rows n log bo arr buf)items).
{ apply(YyO e site hp hp _ items Group(N.le_refl _)Dom Byte).
intros item b len a I Seg[Left Right].
pose proof(Ydw e hp item b len(proj1(proj1 Group item I))Seg)as Span.
pose proof(YekR e bs _ _ _ Bind Floor item I)as TableFloor.
apply(Words hp a He);lia. }
intros last xs Slots Ready.
assert(E:xs=items)by(exact(Yv9 site last hp bs _ xs items Slots Bt Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
End QcFU.
Module QcFV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qcx QhN Qdw QaD Qau Qat QbO Qa0 Qbi Qas Qc2 Qae Qbm QaT.
Open Scope N_scope.
Import QK0 QcC Qaz Qa9 Qkk QJS.
Import List.
Import ListNotations.
Definition Yhkh {F}(s:state 64 F)bs arr:=forall tx hp old fresh owns,FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp owns(old++fresh) ->Yei1(YE bs)arr(old++fresh).
Theorem Yhki {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcQ bs pl rows n bo arr ts log buf reg s ->reg(YE bs)(w2n bo-w2n(YE bs)) ->reg bo(Yds bo arr) ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->Yhkh s bs arr.
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)Gap Rec Lo Hi tx top xs ys owns Named Bslots Tslots Group.
rewrite T in Named;injection Named as<-.
destruct(Yrs s h top bs ts _ _ old fresh xs ys _ _ Bl Tr Gr Bslots Tslots Group)as(<- & <-).
intros item I b len Seg.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Gap Seg)as G.
pose proof(Apart h old fresh Ptr Bl Tr Gr item I _ _ b len Rec Seg)as R.
assert(Pos:0<len).
{ destruct(proj1(proj1 Gr item I))as(_&_&St&_).
unfold YV,YIi,Yr5 in Seg.
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
unfold YU,Yds in*;lia.
Qed.
Theorem Yhkj {F}(e site:state 64 F)bs pl rows n bo arr tx log buf fence base:Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) -> (forall hp old fresh,List.Forall2(YaU e bs)(block_rows++[YaL])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yeq e hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->Yei1 base arr(old++fresh)) ->Yn e fence ->88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->forall msg first,YPl site msg fence first ->YaV site bs tx msg fence first(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)base arr) /\Yej7 site bs tx fence.
Proof.
intros Group Gap Fence Lo A B Dom Byte Bs Ts Older msg first(top&warm&Top&Al&Lim&Room&Before&End&Rows&Pair&Distinct&Low).
exact(Yej8 e site bs pl rows n bo arr tx log buf msg fence first top warm base Group Gap Fence Top Al Lim Lo A B Room Before End Dom Byte Bs Ts Older Rows Pair Distinct Low).
Qed.
Definition Yhkk {F}(e:state 64 F)bs pl rows n bo arr base:=forall tx log buf,Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->forall hp old fresh,List.Forall2(YaU e bs)(block_rows++[YaL])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yeq e hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->Yei1 base arr(old++fresh).
Lemma Yhkl {F}(e:state 64 F)bs pl rows n bo arr:Yhkh e bs arr ->Yhkk e bs pl rows n bo arr(YE bs).
Proof.
intros Gap tx log buf(h&old&fresh&H&_&_&_&_&_&Name&_)hp xs ys Bl Tr G.
exact(Gap tx hp xs ys _ Name Bl Tr G).
Qed.
End QcFV.
Module QcFW.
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
Import QJ Qan QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaI Qnx Qan QKG Qmv Qae Qau Qb1M Qh5 Qa5 Qb1c QFu QS2 QaM.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YD(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab).
Definition warming_key_count {F}(a:state 64 F):=exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a/\warming_listed_rows a.
Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YD(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YNz 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)).
Example ordinary_message_cuts:first_before YmK Yol(Ydv false)=Some YkG/\ first_before Yfk YmK(Ydv false)=Some YeH.
Proof. vm_compute;split;reflexivity. Qed.
Import QCB QJS Qb3d QSD Qb3c Qof QZ Qaa.
Import Parameters.
Definition Yhkm {F}(e:state 64 F)lower:=forall a,caller_path YmK YkG a YeH e ->lower<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yl e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0).
Theorem Yhkn {F}(e site:state 64 F)msg first fence:Yn e fence ->YPl site msg fence first ->Yek0 site msg(Yemp e) ->Yl site msg 24=Word(n2w 0) ->warming_origin e site msg -> (forall a,caller_path YmK YkG a YeH e ->clock site<=clock a -> (forall tx,Ya e(strlit "tx")tx ->Yl e tx 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\ (forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yl a te 152=Word(n2w 0)) -> (forall a u,caller_path YmK YkG a YeH e ->Yn a msg -> (forall h,Yn e h ->w2n h<=w2n msg) ->reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall y,88<=w2n y ->w2n y+8<=w2n msg ->memory u y=memory a y) ->Yejp u(clock site)(fence+n2w 152)%w) ->YhR site msg fence.
Proof.
intros Hp(top&warm&_&_&High&_&Fit&End&_) (key&K&_&_&Value)Zero(a&Path&Visit&M&Ha&Limit&Order&Header&Older&_)Count Read.
rewrite Zero in K;injection K as<-.
destruct(Count a Path(Yas _ _ _ _ Visit)Value)as(te&Hte&Floor&Named&Below&Z).
unfold Yn in Hte,Hp;rewrite Hp in Hte;injection Hte as<-.
specialize(Below msg Ha).
assert(Cap:w2n msg+176<=scratchStart).
{ change(w2n top<=2952790016)in High;change(w2n msg+176<=2952790016);lia. }
split;[exact Cap|split;[exact Below|split]].
- apply(Header 8(Word fence)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(Yemi a sn s1 msg tab M Ha Limit At Edge Htab)fence Named).
- unfold Yl in*;apply eq_trans with(memory a(fence+n2w 152)%w);[|exact Z].
apply Older;[rewrite Yq|rewrite Yq|intros u R Send Mem;exact(Read a u Path Ha Order R Send Mem)];change(dimword 64)with 18446744073709551616 in*;change scratchStart with 2952790016 in*;lia.
Qed.
End QcFW.
Module QcFX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qb2U Qcx Qdw QaD Qau Qat QbO Qa0 Qbi Qas Qb3 Qc2 Qae QbV QTm Qbm Qad QaT.
Open Scope N_scope.
Import QJS.
Theorem Yhko {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm(extra:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Ya6 e bs pl rows n bo arr tx log builder -> (forall hp old fresh,Yn e hp ->List.Forall2(YaU e bs)(block_rows++[YaL])old ->List.Forall2(YaU e tx)tx_rows fresh ->Yeq e hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall r,List.In r(old++fresh) ->Yau extra r) ->Yn e fence ->Yn site top ->aligned 3 top ->w2n top<=w2n Yy -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n fence) ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->List.Forall2(YaU site msg)message_access_rows warm ->Yeq site top(fun _ _=>False)warm ->List.NoDup(map Yo warm) -> (forall r,List.In r warm ->w2n first<=w2n(Yo r)) ->YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/extra b len) /\ Yej7 site bs tx fence.
Proof.
intros builder(h&old&fresh&H&A&L&Before&End&B&T&Bl&Tr&ND&G&Bounds)Gap Fence Top Al Hi Extra Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr builder tx)tx)in*.
pose proof(Gap h old fresh H Bl Tr G)as Separated.
assert(Cells:forall item b len a,List.In item(old++fresh) ->YV item b len ->YD b len a ->memory site a=memory e a).
{ intros item b len a In Seg[Lo Up];destruct(proj1 G item In)as(Ready&Apart).
destruct(Ydw e h item b len Ready Seg)as(Begin&Stop).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]).
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in*;destruct Prefix;apply Keep;lia. }
destruct(YeAI e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G(N.le_refl _)ltac:(pose proof(w2n_lt h);lia)ltac:(pose proof(w2n_lt h);lia)Dom Byte ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])ltac:(split;[exact Dom|intros x[Lo Up];apply Keep;lia])Cells)as(BlS&TrS&Old).
set(extended:=fun b len=>reg b len \/extra b len).
assert(Range:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len[I|I];[exact(Bounds b len I)|exact(Extra b len I)]. }
assert(Protected:Yeq site h extended(old++fresh)).
{ split;[|exact(proj2 Old)];intros item I;split;[exact(proj1(proj1 Old item I))|].
intros b len d size[Reg|Ex]Seg;[exact(proj2(proj1 Old item I)b len d size Reg Seg)|exact(Separated item I b len d size Ex Seg)]. }
destruct(Yej6 site h first top extended(old++fresh)warm Protected ND(fun b len O=>proj2(proj2(Range b len O)))ltac:(lia)ltac:(lia)Warm Unique Low)as(Full&Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R&Apart);split;[exact R|].
intros b len d size[[O|New]|Rec]Sg;apply(Apart b len d size);try exact Sg;unfold Yai,extended;tauto.
- intros b len[[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len(or_intror Rec))];try lia.
Qed.
End QcFX.
Module QcFY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qdw QaD Qat Qas Qae QaT.
Open Scope N_scope.
Import QK0 QJS QcFX.
Theorem Yhkp {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra:YcQ bs pl rows n bo arr tx log buf extra e ->Yn e fence ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YPl site msg fence first ->YaV site bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len) /\Yej7 site bs tx fence.
Proof.
intros(Group&Bounds&Sep)Fence D B Bs Ts Keep(top&warm&Top&Al&Max&Start&Msg&Fit&Bind&Warm&Unique&Low).
exact(Yhko e site bs pl rows n bo arr tx log buf msg fence first top warm extra Group Sep Fence Top Al Max(Bounds fence Fence)Start Msg Fit D B Bs Ts Keep Bind Warm Unique Low).
Qed.
Import QSD Qb3c Qmv Qb3P QU QWQ QZ Qek.
Theorem Yhkq {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first extra sender:YcQ bs pl rows n bo arr tx log buf extra e ->Yn e fence ->Ya e(strlit "sender")sender ->Ycg 20 extra sender ->memaddrs site=memaddrs e ->be site=be e ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->YPl site msg fence first ->warming_origin e site msg ->let regions:=fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len in Yl site msg 16=Word sender/\Ycg 20 regions sender/\YaV site bs tx msg fence first regions.
Proof.
intros Layout Fence Sender(Fit&Cover)D B Bs Ts Keep Tables(a&Path&_&M&Ha&Limit&_&Header&_)regions.
split.
- refine(Yemj a site msg sender M Ha Limit _ Header).
unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path(proj1(proj2 environment_sender_slots)));exact Sender.
- split;[split;[exact Fit|intros w W;destruct(Cover w W)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)]|].
exact(proj1(Yhkp e site bs pl rows n bo arr tx log buf msg fence first extra Layout Fence D B Bs Ts Keep Tables)).
Qed.
End QcFY.
Module QcFZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcb QKd Qe2 Qc4 Qcx Qas QG QN QT QJ QQ Qai Qnx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Y3l {F}(start s mid:state 64 F)system lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(YSp system)s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->lower<=clock mid ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YSp system)s(Ydv system)mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P At Fresh Clock C CellOrder.
rewrite checked_transaction_fresh_prefix in At|-*.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeAl start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeEF start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf))))))).
Qed.
End QcFZ.
Module QcFa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qas Qcx QZ Qab QU Qc7 QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC QET Qh5 QqO Q65 QWQ.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG QgG Qbd QaW QXX QcF4 QcFO Q9O QXD Qag QeA Qa6 QS2 QET QcFG QbXw QdZ Qgn Qr5 QbYG QWQ QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaI Qak QbY Qc4 Qcb QZ Qab Qnx Qh5 QJH Qcx Qas Qe2 QaM.
Import Parameters.
Import Qcb Qe2 Qc4 Qcx Qas Qak QG QN QT QJ Qaf QQ QY Qai Qnx QcFQ QET QcFZ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot Yfk(strlit "sender")Ygv=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YV6 {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(s mid:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae s ->evaluate(Qc4.fresh_tx_call,s)=(None,mid) ->lower<=clock mid -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells s ->YlW bo arr pl rows n bs cells mid/\YeYl bo arr pl rows n bs cells mid.
Proof.
intros M B U P At Fresh Time(c0&H0)Low(Out&Cat).
assert(At2:reached QG.entry_call start(Seq Qc4.fresh_tx_call(Ydv false))s)by exact At.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At2|apply seq_left_run]).
pose proof(Cat c0 H0)as(_& (idx&h&key&log&hdr&tab&_&_&_&_&Klo&Before&End&_) &_).
assert(Bo:88<=w2n bo)by lia.
pose proof(YcyM start s mid lower bo arr(n2w 0)M B Site U P ltac:(pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fresh Bo Out)as OutM.
split.
- split;[exact OutM|intros c H;exact(YeAl start s mid lower bo arr pl rows n bs c M B U P Time Site Fresh(Cat c H))].
- intros c H.
destruct(Y3l start s mid false lower bo arr pl rows n bs c M B U P At Fresh Time(Cat c H)(Low c H))as(tx&log0&buf&dir&floor&_&_&_&Fl&Buf&Al&Tx&Group&Scan&_).
exists tx,log0,buf,dir,floor;auto 8.
Qed.
  Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcQ bs pl rows n bo arr tx log buf regions e/\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage e/\ Ya e(strlit "sender")key/\ (Yis start pl ->Ybe start pl ->YVc pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3l start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YV6 start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(YfK "price")Yfk(Ydv false)=Some Ygv)by(vm_compute;reflexivity).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")YdE Yae=true)FromPre));exact Journal. }
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Tail Cut BoP Jp ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Code Fit Q Sender Order(conj L(conj Cs(conj Sl Rt))))as((Le&Ce&Ee) &Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12(split;[assumption|]).
split;[unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(YhkZ pre m e pl bo(Yhkd pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(YhkZ m p e pl bo).
- exact(YgOj input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia)Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(Y0v start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&entryLog&Before&EndLog&Names).
destruct(Names _ _(reached_root _ _))as(_&_&Named).
destruct(Yo3 input ctxt s0 k out _ p D Ro Site)as(owner&Owner&Key).
pose proof L as((_&_&_&_&_&_&_&_&BsP&_) &_).
rewrite BsP in Owner;injection Owner as<-;rewrite Key in Named;injection Named as<-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia)Arr).
Qed.
End QcFa.
Module QcFb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO QQ QN QJ QaT Qat Qau Qaz Qas Qab Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa9.
Import Qio Qauj Qr5 Qbe QLG.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q6A QXD Qb31 Qb3D Qb3C Qb3B QVw QcDX.
Section AccountCode.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation layout:=(YcQ bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yhkr(s t:state 64 F)key:layout s ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->w2n addr+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n addr)52 ->YFn s tx key ->YFn t tx key.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above Bound Gl Dom Byte Around S.
pose proof(Ext hp Ptr key 24 Own)as Span.
set(solo:=Yn0(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply Yeho;[exact Al|pose proof(w2n_lt hp);lia]).
refine(Yelr s t tx key ltac:(rewrite Gl;reflexivity)Dom Byte _ S).
intros tab ks ns overlay R O View x Cell.
destruct(Yelw bs pl rows count bo arr tx log buf solo s key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Bl Tr Gr)as(b&len&Owner&Lo&End).
apply Around;destruct Owner as[(-> & ->)|[[Void|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;try(right;lia).
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(_&Away).
specialize(Away addr 64 b len(active_key_region bs pl rows count bo arr tx log builder)Seg).
unfold YU in Away;lia.
Qed.
Theorem Yhks(s t:state 64 F)key rv:mapped s ->layout s ->extra addr 64 ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->query_owned extra key ->YFn s tx key ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YFn t tx key.
Proof.
intros M Layout Own KeyRegion Al Above Key Low Bound Q S Run.
destruct(YeBm s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- refine(Yelr s t tx key _ Dom Byte _ S);[rewrite(f_equal snd Data:globals t=globals s);reflexivity|].
intros;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- pose proof(YelN s u bs pl rows count bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
pose proof(Yhkr s u key Layout KeyRegion Al Above Bound Gl Dom Byte Around S)as Su.
pose proof(Yhi3 bs pl rows count bo arr tx log buf extra u mid key(path_mapped _ _ _ _ M At)Lu Own Bound K Mark Q Su)as Sm.
refine(Yelr mid t tx key _ Df Bf _ Sm);[rewrite(f_equal snd Final:globals t=globals mid);reflexivity|].
intros;rewrite(f_equal fst Final:memory t=memory mid);reflexivity.
Qed.
End AccountCode.
End QcFb.
Module QcFc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qah QQ QG QN QJ QY QbV QbO QaT Qat Qau Qaz Qas Qab Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p.
Import extra.
Import Qb39 Qb3J Q6A Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3D Qb3C Qb3B QcFb Qr5 Qio Qu4.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YRz allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhkt input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YFn u tx key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 key ->w2n tx<=w2n key ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|change(YFn(Yj v)tx key);rewrite Fr;exact W]. }
assert(Calls:YlE checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yj z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key D Out Inner Cell Buf Early End L Scan Exec)as(Lz&Cz&_);refine(conj Lz(conj Cz _)).
destruct(Yo3 input ctxt s0 k out(Yh guestFn_get_code)en D Out Inner)as(block&Name&Key).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&_) &Ext&_).
rewrite Bs in Name;injection Name as<-.
pose proof(YwG input ctxt s0 k out(Yh guestFn_get_code)en _ _ D Out Inner Bs Key)as Ord.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply Yeho;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
refine(Yhks bs pl rows n bo arr tx log buf regions en z key val Me L _ Own Al Above Key ltac:(lia)ltac:(lia)Q W Exec).
left;split;[apply active_key_region|lia].
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);refine(conj Lz(conj Cz _)).
pose proof L as((hp&old&fresh&Ptr&A&Lim&BsEnd&TxEnd&Bs&Ts&Blk&Tr&Unique&Gr&Range) &Ext&_).
pose proof Lz as((_&_&_&_&_&_&_&_&_&Tz&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(Yelr en z tx key ltac:(rewrite Ts,Tz;reflexivity)Dom Byte _ W).
intros tab ks ns overlay ReadSlot O V x CellX;apply Keep.
assert(Own:regions key 24)by(right;auto).
assert(Q:query_owned regions key)by(apply Yeho;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia]).
destruct(Yelw bs pl rows n bo arr tx log buf regions en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q ReadSlot O V x CellX hp old fresh Ptr Blk Tr Gr)as(b&len&Owner&Lo&Top).
destruct Owner as[(-> & ->)|[[[_ High]|(-> & ->)]|(q&I&Bytes&Seg)]];try lia.
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydw en hp q b len Ready Seg)as(B&EndB).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia.
- rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);refine(conj Lz(conj Cz _)).
refine(Yelr en z tx key _ Dom Byte _ W);[rewrite(f_equal snd Data:globals z=globals en);reflexivity|].
intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity. }
apply(Frame(Yj t)t eq_refl).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yj s)eq_refl Initial)).
intros p Sp;apply Ydrv;exact(YcrB checked_account_tail s pair p Sp).
Qed.
End QcFc.
Module QcFd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qh9 QhW Qc1 Qan Qah Qai QQ QG QN QJ Qaf QY QbV QbO QaT Qat Qau Qaz Qas Qab QU Qac Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qb3D Qb3C Qb3B Qag QHD Qkt Qavn QeO QaU QT QKy.
Theorem Yhku input ctxt s0 k en last lower bs pl rows n bo arr tx log buf(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra en ->query_owned extra key ->YFn en tx key ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YFn last tx key.
Proof.
intros D start At Nib NB SB Extra U P((hp&old&fresh&Ptr&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds) &Ext&Apart)Q S Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yelr en last tx key _ Dom Byte _ S).
- exact(Yao(strlit "ts")Yr6(proj1 witness_ts_check) (after_block_read,en)Code(proj2 witness_ts_check)_ _ Run).
- intros tab ks ns overlay R O View x Cell.
destruct(Yelw bs pl rows n bo arr tx log buf extra en key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell hp old fresh Ptr Block Tx Gr)as(b&len&Owner&Lo&End).
apply(YkW en last x rv Code);[|exact Run].
assert(Range:w2n nib+64<=w2n x/\w2n YG<=w2n x/\w2n x+8<=w2n hp).
{ destruct Owner as[(-> & ->)|[E|(q&I&_&Seg)]];[lia|destruct(Extra _ _ E);specialize(Ext hp Ptr b len E);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydw en hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
exact(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Limit(proj2(proj2 Range))Nib(proj1 Range)(proj1(proj2 Range))U P Run Cut).
Qed.
Import Qb38 QaB QaY Qjp.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem Yhkv input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor(extra:word 64->N->Prop)nib key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->query_owned extra key ->Ya s(strlit "addr")key ->(YFn s tx key \/exists h,aligned 3 key/\w2n h<=w2n key/\Yelg s tx h) ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YFn t tx key.
Proof.
intros D start At Nib NB SB Extra FitC FitB FitK U P L C Q A Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof L as((hp&old&fresh&_&_&_&_&_&_&Ts&_) &_).
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
assert(Su:YFn u tx key).
{ destruct Initial as[Marked|(h&Al&Low&Rows)].
- exact(Yels s u tx key Ms A Marked Mark).
- exact(Yelp s u tx key h Ms A Al(proj1 Q)Low Ts Rows Mark). }
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK s u key Ms L C A Q Mark)as(Lu&Cu&_).
assert(Au:Ya u(strlit "addr")key)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached optional s(Yoe optional)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark Ms)as Mu.
destruct(Yd3a _ _ _ _ key rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- change(YFn(Yj t)tx key);rewrite Frame;exact Su.
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
assert(Sm:YFn m tx key)by(change(YFn(Yj m)tx key);rewrite Frame;exact Su).
assert(Lm:YcQ bs pl rows n bo arr tx log buf extra m)by(change(YcQ bs pl rows n bo arr tx log buf extra(Yj m));rewrite Frame;exact Lu).
pose proof(withdrawal_scan_catalog_frame u m _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)as Cm.
pose proof(Yels m z tx key Mm Key Sm Again)as Sz.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK m z key Mm Lm Cm Key Q Again)as(Lz&Cz&_).
assert(Az:Ya z(strlit "addr")key)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ key v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+change(YFn(Yj t)tx key);rewrite Final,Same;exact Sz.
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
assert(Le:YcQ bs pl rows n bo arr tx log buf extra en)by(change(YcQ bs pl rows n bo arr tx log buf extra(Yj en));rewrite Entry;exact Lz).
pose proof(withdrawal_scan_catalog_frame z en _ _ _ _ _ _ _ _ _ _ _ _ Entry Cz)as Ce.
assert(Se:YFn en tx key)by(change(YFn(Yj en)tx key);rewrite Entry;exact Sz).
pose proof(Yelx bs pl rows n bo arr tx log buf extra en f key r Le Me Ae Q Se Record)as Sf.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf c dir floor extra FitC FitB FitK en f key r Me Le Ce Ae Q Record)as(Lf&_).
assert(Lb:YcQ bs pl rows n bo arr tx log buf extra before)by(change(YcQ bs pl rows n bo arr tx log buf extra(Yj before));rewrite Exit;exact Lf).
assert(Sb:YFn before tx key)by(change(YFn(Yj before)tx key);rewrite Exit;exact Sf).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time;change(clock t<=clock last)in Time.
change(YFn(Yj t)tx key);rewrite Final,Last.
refine(Yhku input ctxt s0 k before last lower bs pl rows n bo arr tx log buf extra nib key v D(reached_trans _ _ _ _ _ _ At Visit)_ NB SB Extra U P Lb Q Sb End ltac:(lia)).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Visit));exact Nib.
Qed.
End QcFd.
Module QcFe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QbV QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QKy QxE Qu2 Qfv Qby Qaw QT Qic QaB QbC.
Local Abbreviation account:= (Yh guestFn_get_account).
Import QcFd Qb3D Qb3C Qb3B Qb38.
Theorem Yhkw input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr -> (YFn s tx addr \/exists h,aligned 3 addr/\w2n h<=w2n addr/\Yelg s tx h) ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YFn t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Initial Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YxI in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(Yhkv input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB EF Cell Buf Key U P Le Ce Q eq_refl Initial Get Time)as Sz.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
change(YFn(Yj t)tx addr);rewrite Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Sz].
assert(E:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
refine(Yelr b mid tx addr Tg Dom Byte _ Sz).
intros tab ks ns overlay R O View x CellX;apply Keep.
destruct(Yelw bs pl rows n bo arr tx log buf extra b addr tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x CellX hp old fresh Ptr Block Tx Gr)as(base&len&Owner&Lo&EndX).
destruct Owner as[(-> & ->)|[Ereg|(q&I&_&Seg)]];[lia|specialize(Ext hp Ptr base len Ereg);lia|].
destruct(Ydw b hp q base len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia.
Qed.
Theorem Yhkx input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr h rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->aligned 3 addr ->w2n h<=w2n addr ->Yelg s tx h ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YFn t tx addr.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Al Low Empty Run Cut.
refine(Yhkw input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv D At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr _ Run Cut).
right;exists h;auto.
Qed.
End QcFe.
Module QcFf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv Qb30 QS3 Qbt Qji QaU.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Definition checked_account_tail:=match YelI with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example Ye8k:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yell:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb38 Qb3B QcFe.
Theorem Yhky input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yelg s tx h ->query_owned regions key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YFn next tx key/\ YcQ bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor.
Proof.
intros regions D start U P At Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yell as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YelJ input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye8k in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yelg en tx h).
{ apply(Yelh s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhkx input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcFf.
Module QcFg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qai QG QN QJ Qaf QY QaT Qat Qaz Qas Qab QU QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC.
Local Abbreviation mark:=(YfK "sender").
Import Q9I Q9J QET Qh5 Q2a Q65 Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K QKG.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Qb3L QcFI QcFK QXD QcFG QcFL QcFc QcFf Qb3B Qb38.
Theorem Yhkz input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path Yfk YeH e Ygv p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yelg p tx h ->YcQ bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->exists bound,child_run Ygv p Yun bound/\caller_path Yfk YeH e Yun bound/\ Ya bound(strlit "sender")key/\YFn bound tx key/\ YcQ bs pl rows n bo arr tx log buf regions bound/\withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall storage,w2n bs<=w2n arr ->w2n arr+128<=floor ->w2n tx+72<=w2n storage ->YiH tx storage p ->YiH tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp.
destruct(YSE Yfk YeH e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaer Yun eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yal p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb3L.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb3L.YemB p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(Yhky input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P(reached_trans _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce)as(next&last&Visit&End&Final&Send&Sm&Lm&Cm).
pose proof Empty as(_&Htx&_).
destruct(Yhkt input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Sm)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender|].
split;[change(YFn(Yj z)tx key);rewrite Final;exact Sz|].
split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj z));rewrite Final;exact Lz|].
split;[exact(withdrawal_scan_catalog_frame last bound _ _ _ _ _ _ _ _ _ _ _ _ Final Cz)|].
intros storage Ord Fl Above Ep.
exact(proj2(proj2(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB Ord Code Fl Tx Buf Low Fit Q Se Lp Ce Above Ep))).
Qed.
End QcFg.
Module QcFh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qzn Qbk QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Q2a Q9g Q65 QWQ Q8p Qb30 Qbt.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K QKG Qb3L QyJ.
Local Abbreviation mark:=(YfK "acct").
Definition second_account_site:=match first_before mark Yfk Yun with Some q=>q|None=>Skip end.
Import Qb3O Qb3N QXD Qdr QcFG QcFe Qb3C Qb3B.
Theorem Yhl0 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Yun p ->caller_path Yfk YeH e Yun p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YFn p tx key ->exists bound,reached Yun p YqS bound/\ caller_path Yfk YeH e YqS bound/\ Ya bound(strlit "sender")key/\YcQ bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\YFn bound tx key/\ (forall storage,w2n tx+72<=w2n storage ->YiH tx storage p ->YiH tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Marked.
destruct ProofBatch0076.Qb3O.shape_checks as(First&Pure&Slots&Shape).
destruct(YxQ mark Yfk _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(YdNa _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YSE Yfk YeH e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]YqS eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YGE input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbk.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(MarkEn:YFn en tx key).
{ change(YFn s tx key);refine(Yelr p s tx key _ _ _ _ Marked).
- rewrite(f_equal snd Data:globals s=globals p);reflexivity.
- rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)).
- exact(Qbk.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head)).
- intros;rewrite(f_equal fst Data:memory s=memory p);reflexivity. }
pose proof(Yhkw input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name(or_introl MarkEn)Run ltac:(lia))as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros storage Above Empty.
assert(Ee:YiH tx storage en).
{ change(YiH tx storage s);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QcFh.
Module QcFi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO QN QJ QbV QbO QaT Qat Qau Qas Qab QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa9.
Import Qr5 Qbe QLG.
Import panLang.
Import QT.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q6A Qb3D Qb3C Qb3E QVw Qb3F Qb3G.
Lemma Yhl1 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:YcQ bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall x,w2n bs<=w2n x ->memory t x=memory s x) ->Yem6 live s tx key ->Yem6 live t tx key.
Proof.
intros((h&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&Gr&Range) &Ext&Apart)Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=Yn0(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply Yeho;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,Yelu bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b&len&Owner&Lo&End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q&I&Bytes&Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready&Sep).
destruct(Ydw s hp q b len Ready Seg)as(B&Top).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base&_);unfold sourceBase in Base;lia. }
destruct live.
- exact(Yem4 bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(Yelr s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(Yelw bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End QcFi.
Module QcFj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO QQ QN QJ QbE QaT Qat Qau Qas Qaa QZ Qab QU Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa9.
Import Qr5 Qbe QLG.
Import panLang.
Import QT QcH.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q6A Qb3D QatS QdQ Qfg QaMi Qb3E QaMk Qp4.
Lemma Yhl2 {F}(s:state 64 F)hp item ks ns key(extra:word 64->N->Prop):YaB s hp item ->Yaw item=20 ->table_stride item=24 ->Yau extra item ->query_owned extra key ->Ye81 s(Yo item)ks(n2w 24)ns(n2w 1)key -> ~Ye80(Yo item)ks(n2w 24)ns(n2w 1)key(Yb6 ns(n2w 1)(n2w 8)).
Proof.
intros(Base&Width&Wide&Min&Ak&An&Ao&End&Shape)Size Str Apart[Fit Query]V.
set(a:=table_arrays_at item)in*;set(cap:=Yde a)in*.
assert(Ix:1<=cap)by(unfold cap,Yde;lia).
assert(L:exists pos,YdN s(Yo item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L&_)|(p&q& ((L&_) &_) &_)];eauto. }
destruct L as(pos& (Lo&Room&Lim) &KL&KN&_&_&_&_& [_ K] & [_ N] &_).
destruct V as(_&_& [_ K'] & [_ N'] &_);rewrite K in K';injection K' as<-;rewrite N in N';injection N' as<-.
set(ns:=array_nodes a)in*.
assert(At8:w2n(Yb6 ns(n2w 1)(n2w 8))=w2n ns+40).
{ rewrite(YsI ns(n2w 1)(n2w 8)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(8<32);lia)).
change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 8:word 64))with 8;lia. }
intros[(off&Off&Header)|[Tag|(j&J& [Stored|Asked])]].
- assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
rewrite Header,Yq in At8 by(pose proof(w2n_lt ns);lia);lia.
- rewrite Tag,(YsI ns(n2w 1)(n2w 24)cap ltac:(pose proof(w2n_lt(array_order a));lia)Ix ltac:(change(24<32);lia))in At8.
change(w2n(n2w 1:word 64))with 1 in At8;change(w2n(n2w 24:word 64))with 24 in At8;lia.
- destruct(Ybme(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia)Ix ltac:(pose proof(w2n_lt ns);lia))as(_&Words).
assert(Q:YcI(array_keys a+n2w 1*n2w 24)%w 20(Yb6 ns(n2w 1)(n2w 8))).
{ exists j;split;[exact J|rewrite Stored;unfold YcNW;rewrite(proj1 WORD_ADD_0);reflexivity]. }
destruct(Words _ Q);lia.
- assert(Q:YcI key 20(Yb6 ns(n2w 1)(n2w 8)))by(exists j;auto).
destruct(Query _ Q)as(b&len&R&Low&High).
assert(Seg:YV item ns((cap+1)*32))by(right;right;left;auto).
specialize(Apart b len ns _ R Seg);unfold YU in Apart;lia.
Qed.
Theorem Yhl3 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra tab key value ret:YcQ bs pl rows count bo arr tx log buf extra s ->Y8N s tx key ->Yl s tx 16=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y8N t tx key.
Proof.
intros Group((Ts&r&rk&rn&Read&View&Lane) &o&ok&onode&Over&Ov)Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as<-.
pose proof Group as((hp&old&fresh&Ptr&A&Limit&BsFit&TxFit&Bs&Ts' &Block&Tx&Unique&Gr&Range) &Ext&Apart).
set(row:=Build_record_table 16 20 24 32).
destruct(Ybv s tx _ fresh row Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yl s tx 16=Word(Yo item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In item(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Outside:~Ye80 tab ok(n2w 24)onode(n2w 1)key(Yb6 onode(n2w 1)(n2w 8))).
{ rewrite Addr in Ov|-*;apply(Yhl2 s hp item ok onode key extra(proj1(proj1 Gr item I))Size Str(Apart hp old fresh Ptr Block Tx Gr item I)Q Ov). }
destruct(Yem0 bs pl rows count bo arr tx log buf extra s t tab key value ret Group Slot M T K V Q Run r rk rn Read View)as(Keep&Header).
set(accept:=fun(base idx:word 64)=>base=onode/\idx=n2w 1).
destruct(YcNc s t tab key(Word value)ret accept M T K V(Ye82 s tab ok(n2w 24)onode(n2w 1)key accept Ov(conj eq_refl eq_refl))Run)as(G&base&idx& (-> & ->) &Value&Other).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
split.
- split;[rewrite G;exact Ts|exists r,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(Ye83 s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ok,onode;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|].
apply(Ye83 s t _ _ _ _ _ _ D E);[|exact Ov].
intros x Cell;apply Other;intro X;subst x;contradiction.
Qed.
End QcFj.
Module QcFk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN Qa0 Qae Qaa QZ.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QcF7 QlH QLG QT Qe2 Qab QJ QU Qaz QaT Qac Qb3E QcFj Qb3F Qb3C Qb3D Qb3B QVw.
Theorem Yhl4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YFn s tx key \/Y8N s tx key) ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Y8N t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V Own Align Above Status Q Run.
pose proof Q as(Fit&Cover).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y2i(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
set(solo:=Yn0(fun _ _=>False)key).
assert(Ticket:query_owned solo key)by(apply Yeho;[exact Align|pose proof(Bounds hp H key 24 Own);pose proof(w2n_lt hp);lia]).
assert(G:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(PeerKeep:forall x,Yelu bs pl rows n bo arr tx log buf solo s x ->memory en x=memory s x).
{ intros x Geo;destruct(Yem5 bs pl rows n bo arr tx log buf key s extra hp Layout H Own ltac:(lia)Above x Geo);apply Write;assumption. }
change(Y8N(Yj t)tx key);rewrite Frame.
destruct Status as[Empty|Present].
- refine(Yem1 bs pl rows n bo arr tx log buf extra en fin tab key value rv Le _ Align Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
refine(Yelr s en tx key G Dom Byte _ Empty).
intros r ks ns o R O Vw x X;apply PeerKeep.
exact(Yelw bs pl rows n bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Ticket R O Vw x X).
- refine(Yhl3 en fin bs pl rows n bo arr tx log buf extra tab key value rv Le _ Se(path_mapped _ _ _ _ M At)Te Ke Ve Q Body).
exact(Yem4 bs pl rows n bo arr tx log buf key s en ltac:(pose proof(w2n_lt hp);lia)Ticket G Dom Byte PeerKeep Present).
Qed.
End QcFk.
Module QcFl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ Qaz QaT QEC Qa0 QaA.
Import extra.
Import QcFk Qb3E Qb3B.
Theorem Yhl5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key -> (YFn s tx key \/Y8N s tx key) ->query_owned extra key ->evaluate(YGm TransactionWrite expr out,s)=(None,t) ->Y8N t tx key.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Own Align Above Status Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yo item)in*.
assert(Dst:eval s(YGo TransactionWrite)=Some(ValWord tab))by(exact(YEi s "ts" tx 16 tab Ts Slot)).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
exact(Yhl4 en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Own Align Above Status Q Body).
Qed.
End QcFl.
Module QcFm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 QaT Qbm Qcq.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl Qax QRR QEC Qab3 Qbf QbC Qic QaY QaB QbQJ.
Section Commit.
Context {F:Type}(Pre P:state 64 F->Prop)(addr:word 64).
Hypothesis PreFrame:forall s t,Yj t=Yj s ->Pre s ->Pre t.
Hypothesis Data:Yd3R P.
Hypothesis Put:forall s t e1 e2 val,mapped s ->P s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YGm TransactionWrite e1 e2,s)=(None,t) ->P t.
Hypothesis Clear:forall s t rv,mapped s ->P s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return rv),t) ->P t.
Hypothesis First:forall s t e1 e2 val,mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YGm TransactionWrite e1 e2,s)=(None,t) ->P t.
Local Lemma frame s t:Yj t=Yj s ->P s ->P t.
Proof. intros E;apply(Data s t(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). Qed.
Local Lemma Yhl6 s t val e1 e2:mapped s ->Pre s ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->P t.
Proof.
intros M W A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en fin rv eq_refl E)as(u&Call&End).
exact(frame u t(eq_trans Exit(Ykz _ _ _ _ End))(First en u(Var Local(strlit "addr"))(Var Local(strlit "a"))val Me(PreFrame s en Entry W)K Va Call)).
Qed.
Theorem Yhl7 s t val ret:mapped s ->Pre s ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros M S A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yhl6 s u val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Reads end.
injection Reads as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:P b)by(exact(Data u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
lazymatch goal with|- P ?fin=>apply(frame last fin eq_refl)end;apply(frame z last(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(frame fin z Exit(ProofBatch0091.QbQJ.Yg2H P addr Data Put Clear en fin v0 Me(frame b en Entry Up)Addr E)).
Qed.
End Commit.
End QcFm.
Module QcFn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0 QZ.
Open Scope N_scope.
Import Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ QU Qaz QaT QEC QaB Qa0.
Import extra.
Import QcFA Q9g Q3u Qdr Qab3 Qaj Qaaz QRR QaB QcL Qic QcFB QcFl QcFm Qb3F Qb3E Qb3B QVw.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Local Abbreviation inv:= (sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage(F:=F)).
Local Abbreviation status s:= (YFn s tx key \/Y8N s tx key).
Theorem Yhl8(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Y8N t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
set(Pre:=fun u:state 64 F=>inv u/\status u).
set(Post:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\ inv v/\Y8N v tx key).
assert(PreFrame:forall u v,Yj v=Yj u ->Pre u ->Pre v).
{ intros u v Frame[I S];split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage u v Frame I)|].
change(status(Yj v));rewrite Frame;exact S. }
assert(Data:Yd3R Post).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8. }
assert(Get:forall u,Post u ->inv u/\Y8N u tx key).
{ intros u(v&Mv&D&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv D Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst D:memory u=memory v)as Mem;pose proof(f_equal snd D:globals u=globals v)as Gl.
split;[unfold sender_commit_invariant,YeB,Yl;rewrite Mem,Gl;auto 8|].
pose proof Lv as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_) &Ext&_).
refine(Yem4 bs pl rows n bo arr tx log buf key v u ltac:(pose proof(w2n_lt hp);lia)_ ltac:(rewrite Gl;reflexivity)Dom Byte _ W).
- apply Yeho;[exact Al|pose proof(Ext hp Ptr key 24 Own);pose proof(w2n_lt hp);lia].
- intros;rewrite Mem;reflexivity. }
assert(Write:forall u v e1 e2 value,mapped u ->Pre u ->eval u e1=Some(ValWord key) ->eval u e2=Some(ValWord value) ->evaluate(YGm TransactionWrite e1 e2,u)=(None,v) ->Post v).
{ intros u v e1 e2 value Mu((Lu&Cu&J&Cap&Sl&Rt) &S)A V Write.
pose proof(Yhl5 u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Own Al Above S Q Write)as Pres.
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
exists v;split;[exact(YI _ _ _ _ Write Mu)|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold sender_commit_invariant,YeB;rewrite Root;auto 8|exact Pres]. }
refine(proj2(Get t _)).
refine(Yhl7 Pre Post key PreFrame Data _ _ Write s t val ret M(conj Inv Status)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Wr;destruct(Get u Pu)as(I&Present).
exact(Write u v e1 e2 value Mu(conj I(or_intror Present))A V Wr).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Align&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y5g u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YSH u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);exact(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Theorem Yhl9(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->extra key 24 ->aligned 3 key ->w2n tx<=w2n key ->query_owned extra key ->inv s ->status s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Ywk,s)=(Some(panSem.Return ret),t) ->Y8N t tx key.
Proof.
intros M Low Past Tx Floor Cell Buf Code Own Al Above Q Inv Status Addr Value Run.
destruct(YaG _ _ s t ret(eq_refl:falls_through(YBA(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3X s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(StatE:status en)by(change(status(Yj en));rewrite Entry;exact Status).
pose proof(Yhl8 en fin val rv Me Low Past Tx Floor Cell Buf Code Own Al Above Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en Entry Inv)StatE A V Body)as Present.
pose proof(eq_trans(Ykz _ _ _ _ End)Exit)as Last.
change(Y8N(Yj t)tx key);rewrite Last;exact Present.
Qed.
End SenderCommit.
End QcFn.
