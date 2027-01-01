From Candidate Require Import ProofBatch0073 ProofBatch0116 ProofBatch0088 ProofBatch0057 ProofBatch0086 ProofBatch0041 ProofBatch0038 ProofBatch0056 ProofBatch0101 ProofBatch0080 ProofBatch0067 ProofBatch0074 ProofBatch0004 ProofBatch0076 ProofBatch0077 ProofBatch0054 ProofBatch0072 ProofBatch0068 ProofBatch0069 ProofBatch0040 ProofBatch0055 ProofBatch0084 ProofBatch0051 ProofBatch0062 ProofBatch0117 ProofBatch0003 ProofBatch0007 ProofBatch0044 ProofBatch0061 ProofBatch0060 ProofBatch0045 ProofBatch0043 ProofBatch0000 ProofBatch0066 ProofBatch0065 ProofBatch0082 ProofBatch0047 ProofBatch0058 ProofBatch0036 ProofBatch0083 ProofBatch0029 ProofBatch0032 ProofBatch0020 ProofBatch0005 ProofBatch0039 ProofBatch0053 ProofBatch0037 ProofBatch0081 ProofBatch0087 ProofBatch0059 ProofBatch0064 ProofBatch0025 ProofBatch0046 ProofBatch0070 ProofBatch0034 ProofBatch0022 ProofBatch0028 ProofBatch0049 ProofBatch0014 ProofBatch0052 ProofBatch0023 ProofBatch0013 ProofBatch0001 ProofBatch0006 ProofBatch0071 ProofBatch0063 ProofBatch0019 ProofBatch0075 ProofBatch0035 ProofBatch0079 ProofBatch0078 ProofBatch0011 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0089 ProofBatch0042 ProofBatch0026 ProofBatch0024 ProofBatch0002 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0085 ProofBatch0018 ProofBatch0050 ProofBatch0143 ProofBatch0125 ProofBatch0091 ProofBatch0090 ProofBatch0017 ProofBatch0092 ProofBatch0118 ProofBatch0130 ProofBatch0136 ProofBatch0142 ProofBatch0128 ProofBatch0131 ProofBatch0126 ProofBatch0138 ProofBatch0134 ProofBatch0135 ProofBatch0103 ProofBatch0104 ProofBatch0139 ProofBatch0124 ProofBatch0105 ProofBatch0114 ProofBatch0129 ProofBatch0119 ProofBatch0115 ProofBatch0132 ProofBatch0133 ProofBatch0123 ProofBatch0122 ProofBatch0095 ProofBatch0113 ProofBatch0107 ProofBatch0121 ProofBatch0093 ProofBatch0106 ProofBatch0120 ProofBatch0127 ProofBatch0099 ProofBatch0100 ProofBatch0098 ProofBatch0097 ProofBatch0102 ProofBatch0112 ProofBatch0111 ProofBatch0137 ProofBatch0096 ProofBatch0141 ProofBatch0108 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith Relations List Lia.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
Module Qcy1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QbIs QcDk QbMK QGI Qb4Z QJs QbKs QcDi QaZp QcEV QcEW QcEa Qgr QmN QbCq QbCu QbCt QbD6 Qee QbDC Qvw PlacedSites RunInvCont SiteEm Qq3 Qs9 HandlerFam3 CoreSites2 CoreSites3 QvR QxC QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ LinRel LinDom QBR QJ0 QFE QKJ QLB QEr RmdEffect ShaEffect QPe QOR QDq Qk2 Qke QD2 QpM QME QC5 QwW Qmz FirstDirectRows QEH QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 Qawt Qb4T Qawp Qb52 Qb53 Qb54 QiN QlO QgI QYL QiF Qnj Qkb QiP Qr5 Q6A Qb3D Qha Qas5 Qatg QdO QCf QQf Qae2 QgM Qwt QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QbFV QPT Qaeg Qarr QbCl QbD0 Qr7 QbDl Qqb QbDp QXc QdH QoT Qf0 Q4G QAw QeG Qww QP5 QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu Qg2 Qil QiK Qar5 QjF QBh Qj5 Q85 QbY QcM QfS QhJ Qa2 Qpy QMs QKr Q1c FrameIterationWork QaP Qa3 QK4 QCO QkO QtK QmZ MessageFields QIY Qa7 QbM QSF QbF Qbp Qhl QR6 QAi QQt QRa QbKo QfF QS7 Qb3z QkM Qw2 QnC Qb1Z QbJX QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 QFt Qkm QJf Qf9 QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy Qb7l QVk QKD QaE Qaz QsI Qe0 QXd QpI Qmv QcH Q0l QSw Qat Qa9 Qc2 QbO Qca QHK QkY QfA QfO Qht Qb12 Q7E QcDX Qbe QH5 Q8O SiteTracker QyN Qagw QbKk QiZ Qgk QaCs QbX Qdc QaH Qa6 QhI QaM QiB Qlc QaMx Qah QaQ QZJ Qc1 Qai QarB QgV QbKm Qap Q9K QaD Qb3 Qas QaT Qau QhA Qdx Qaj Qab QY QJ Qaq QaV Qf5 QQ QG Qaf Qac Qby QcG QaR QU QN QT ProtectedGlobal QcDa QcDZ Qb4B QxM Q9N QcE8 Qcxw QSs QcK Qav Q81 Qb1b Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
  Definition YQA(Ext Kx:word 64->N->Prop)(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(u:S0):= ((Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u Ext/\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,YjO1 child msg a ->memory u a=memory head a) /\ Yv3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child/\storage_before u tx fence/\Ydl u tx) /\ Y7 u bs tx msg fence first(fun b len=>owns b len \/Kx b len).
Lemma YjOj start depth after entry st head(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)wsF nib initial:delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\owns(n2w 88)(w2n bs+80-88) /\owns(YE bs)64/\owns log YP/\w2n written<=w2n second.
Proof.
intros[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0]. pose proof dc_regions0 as Cover.
split;[apply Cover;left;left;left;auto|split;[apply Cover;left;right;auto|split;[exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))|]]].
split;[exact(Cover _ _(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))|].
split;[apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;left;left;split;reflexivity|].
split;[apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;right;split;reflexivity|lia].
Qed.
  Definition YjOk:=Eval vm_compute in Nat.iter 14 call_step(List.nodup mlstring_eq_dec(strlit "htab_set"::strlit "acct_empty"::strlit "ws_get_account_optional" ::strlit "charge_gas"::strlit "charge_state_gas"::strlit "acct_copy"::strlit "keccak256"::strlit "alloc"::ep_callees(Yh guestFn_get_code))).
Definition YjOl(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YjOk.
Lemma YjOm:forallb(YaD Yz6 YjOl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma leaf_free {F} f(s:state 64 F)xs b ls rt q u:YjOl f=true ->panSem.code s=Yi ->QJ.entry_call s f xs b ls rt ->reached b(set_locals ls(dec_clock s))q u ->Yz6 q=false.
Proof.
intros Ok C Enter At.
exact(YaR Yz6 YjOl YjOm b(set_locals ls(dec_clock s))q u C(YeI Yz6 YjOl YjOm s f xs b ls rt C Enter Ok)At).
Qed.
Lemma YjOn {F} body(e:state 64 F)q u:forallb(excludes_site Yz6 YjOl)(YBP body)=true ->forallb YjOl(ep_callees body)=true ->panSem.code e=Yi ->reached body e q u ->Yz6 q=true ->q=body/\u=e.
Proof.
intros Heads Calls C At Want;destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
assert(X:excludes_site Yz6 YjOl p=true).
{ destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI Yz6 YjOl YjOm e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here). }
rewrite(YaR Yz6 YjOl YjOm p s q u Cs X In)in Want;discriminate Want.
Qed.
Lemma YjOo {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_get_code)e q u ->Yz6 q=true ->q=Yh guestFn_get_code/\u=e.
Proof. apply YjOn;vm_compute;reflexivity. Qed.
Theorem getter_sites(root:prog 64)(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(en:S0)q u:Yhi7 root ->Yfm YmL(Yep7 Yhi6 7)root=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head root en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached root en q u ->cut<=clock u+1 ->Yz6 q=true ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u.
Proof.
intros Src Checked D start U P Ctx Ren Addr Fit QK Pen At Cut Want.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&_&_&Ord).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ dc_head0 Ren)as Re.
pose proof(reached_trans _ _ _ _ _ _ dc_depth_head0 Ren)as RD.
pose proof(reached_trans _ _ _ _ _ _ dc_st_head0 Ren)as Rst0.
pose proof(path_mapped _ _ _ _ M Re)as Men.
assert(Keys:forall p0 u0,reached Yev st p0 u0 ->FLOOKUP(globals u0)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u0)YaF=Some(ValWord nib))by(intros p0 u0 R;exact(conj(proj1(dc_keys0 p0 u0 R))(proj2(proj2(dc_keys0 p0 u0 R))))).
set(Q:=YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(@Yhit _ Ext head s z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Ms Pre Ord Eq Dm Bm). }
assert(Leaves:forall a f xs x b ls rt o z,Yhi6 f=true ->reached root en a x ->YJ a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(b,call)=(o,z) ->Yah o ->cut<=clock z ->Q call ->Q z).
{ intros a f xs x b ls rt o z Leaf Ax Here Enter call Ev Flow Late Live.
unfold Yhi6 in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Setter|Empty]|Ws];apply bool_decide_spec in Setter||apply bool_decide_spec in Empty||apply bool_decide_spec in Ws.
- subst f;exact(Yhjc root head en x z a xs b ls rt o child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first key Src Men Addr dc_frame0 dc_sub0 Fit QK Ax Here Enter Ev Flow Live).
- subst f;pose proof(Ybz _ en a x _ xs b ls rt Ax Here Enter)as Inside.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Re Ax))as Cu.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Id;change(b=Yh guestFn_acct_empty)in Id;subst b.
destruct Live as(Jc&KRc).
exact(Yhjb input ctxt s0 k head x z child xs _ ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first D(reached_trans _ _ _ _ _ _ Re Inside)Enter Ev Flow KRc dc_frame0 Pre Ord Jc).
- subst f;destruct Live as(Jc&KRc).
exact(Yhjg root input ctxt s0 k head en x z depth after a child xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib cut D dc_depth0 dc_after0 dc_layout0 RD Rst0 U P Ax Here dc_nib0 dc_sponge0 Keys dc_bs0 KRc Enter Ev Flow Late dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord Jc). }
assert(Free:YjOB Yz6 root=true)by(destruct Src as[->|[->|[->| ->]]];vm_compute;reflexivity).
destruct(YjOH Yz6 YjOO YjOP root en Q cut(fun _=>false)Yhi6 Men Same(fun a x r z Bad=>ltac:(discriminate))Leaves 7 q u Free Checked Pen At Cut Want)as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&_&In)]];[exact Done|discriminate Bad|exfalso].
assert(Ok:YjOl f=true).
{ unfold Yhi6 in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[E|E]|E];apply bool_decide_spec in E;subst f;vm_compute;reflexivity. }
rewrite(leaf_free f x xs b ls rt q u Ok(proj1(path_mapped _ _ _ _ Men Ax))Enter In)in Want;discriminate Want.
Qed.
End Qcy1.
Module Qcy2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QbIs QcDk QbMK QJs QcDi QaZp Qgr QmN QbCq QbCu QbCt QbD6 Qee QbDC Qvw PlacedSites RunInvCont SiteEm Qq3 Qs9 HandlerFam3 CoreSites2 CoreSites3 QvR QxC QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ LinRel LinDom QBR QJ0 QFE QKJ QLB QEr RmdEffect ShaEffect QPe QOR QDq Qk2 Qke QD2 QpM QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QiN QlO QgI QYL QiF Qnj Qkb QiP Qr5 Qb3D Qha Qas5 Qatg QdO QCf Qae2 QgM Qwt QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qaeg Qarr QbCl QbD0 Qr7 QbDl Qqb QbDp QXc QdH QoT Qf0 Q4G QAw QeG Qww QP5 QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c FrameIterationWork QaP Qa3 QK4 QCO QkO QtK QmZ MessageFields QIY Qa7 QbM QSF QbF Qbp Qhl QR6 QAi QQt QRa QbKo QfF QS7 Qb3z QnC Qb1Z QbJX QaX QJ7 Qb1v Qqf Qb1y Qb1r Qef QF4 QFt Qkm QJf QbKB QEM QbKT QbKI QbKK QbEv QbFE Qjy QVk QsI Qe0 QXd QpI Qmv QcH Q0l Qat Qa9 Qca QHK QkY Qb12 Qbe QH5 Q8O SiteTracker QyN Qagw QbKk QiZ Qgk QaCs QbX Qdc QaH Qa6 QhI QaM QiB Qlc QaMx Qah QaQ QZJ Qc1 Qai QarB QgV QbKm Qap Q9K Qas QaT Qau QhA Qdx Qaj Qab QY QJ Qaq QaV QQ QG Qac Qby QcG QU QN QT ProtectedGlobal QcDa QcDb Qr8 QcDc QcE8 QcT1 Qcxw QSs Qcy1 QcEb QcK QcDd QcEU Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Lemma YjOp Ext Kx head(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (x y:S0):mapped x ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns y.
Proof. intros Ms Pre Ord Eq Dm Bm;exact(@Yhit _ Ext head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Ms Pre Ord Eq Dm Bm). Qed.
Theorem YjOq(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(en:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head(Yh guestFn_validate_authorization_checks)en ->Ya en(strlit "authority")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached(Yh guestFn_validate_authorization_checks)en q u ->cut<=clock u+1 ->Yz6 q=true ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u.
Proof.
intros D start U P Ctx Ren Auth Fit QK Pen At Cut Want.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&OwnKb&_&Ord).
pose proof Ctx as Ctx0;destruct Ctx0 as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ dc_head0 Ren)as Re.
pose proof(reached_trans _ _ _ _ _ _ dc_depth_head0 Ren)as RD.
pose proof(reached_trans _ _ _ _ _ _ dc_st_head0 Ren)as Rst0.
pose proof(path_mapped _ _ _ _ M Re)as Men.
assert(Keys:forall p0 u0,reached Yev st p0 u0 ->FLOOKUP(globals u0)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u0)YaF=Some(ValWord nib))by(intros p0 u0 R;exact(conj(proj1(dc_keys0 p0 u0 R))(proj2(proj2(dc_keys0 p0 u0 R))))).
set(root:=Yh guestFn_validate_authorization_checks)in*.
set(Q:=YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(YjOp Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord Eq Dm Bm). }
pose proof At as At1;unfold root in At1;rewrite validate_shape in At1.
assert(R0:reached Yg9 head(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail)en)by(rewrite<-validate_shape;exact Ren).
destruct(YiP2 _ _ _ _ _ _ _ _ At1)as[Eq|(b&ls&rt&Enter&In)].
{ exfalso;rewrite<-validate_shape in Eq;subst q;vm_compute in Want;discriminate Want. }
assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdG en(strlit "get_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Men)Enter Lk eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _ R0 ltac:(split;reflexivity)Enter)as Inside.
assert(Pcall:Q(set_locals ls(dec_clock en)))by exact(Same en(set_locals ls(dec_clock en))Men eq_refl eq_refl eq_refl Pen).
destruct In as[In|(v&z&Ev&Sh1&Sh2&In)].
{ exact(getter_sites(Yh guestFn_get_account)Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ q u(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D U P Ctx Inside K Fit QK Pcall In Cut Want). }
assert(Czt:panSem.code(set_var(strlit "a")v(set_locals(locals en)z))=Yi)by exact(proj1(YI _ _ _ _ Ev(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ dc_head0 Inside)))).
pose proof(YjOG Yz6 YjOO YjOP validate_tail _ q u Czt ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)In Want)as Late;change(clock u+1<=clock z)in Late.
assert(Qz:Q z).
{ exact(Yhjh(Yh guestFn_get_account)input ctxt s0 k head _ z depth after _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key cut(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D dc_depth0 dc_after0 dc_layout0(reached_trans _ _ _ _ _ _ dc_depth_head0 Inside)(reached_trans _ _ _ _ _ _ dc_st_head0 Inside)U P dc_nib0 dc_sponge0 Keys dc_bs0 K Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord Ev I ltac:(lia)Pcall). }
pose proof(YI _ _ _ _ Ev(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ dc_head0 Inside)))as Mz.
set(e1:=set_var(strlit "a")v(set_locals(locals en)z))in*.
assert(Me1:mapped e1)by exact Mz.
pose proof(Same z e1 Mz eq_refl eq_refl eq_refl Qz)as Qe1.
pose proof(reached_trans _ _ _ _ _ _ dc_st_head0(reached_child _ _ _ _ _ _ R0(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Ev Sh1 Sh2)))as Re1.
assert(LeavesC:forall a f xs x b0 ls0 rt0 o0 z0,YhiC f=true ->reached validate_tail e1 a x ->YJ a f xs ->QJ.entry_call x f xs b0 ls0 rt0 ->let call:=set_locals ls0(dec_clock x)in evaluate(b0,call)=(o0,z0) ->Yah o0 ->cut<=clock z0 ->Q call ->Q z0).
{ intros a f xs x b0 ls0 rt0 o0 z0 Leaf Atq Hq En0 call Ev0 Fl0 _ Live.
apply bool_decide_spec in Leaf;subst f.
pose proof(Ybz _ e1 a x _ xs b0 ls0 rt0 Atq Hq En0)as In0.
pose proof(entry_body _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Me1 Atq))En0)as Id;change(b0=Yh guestFn_get_code)in Id;subst b0.
pose proof(reached_trans _ _ _ _ _ _ Re1 In0)as Full.
exact(Yhja head call z0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first o0(path_mapped _ _ _ _ Me1 In0)dc_frame0 dc_sub0 OwnKb dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_floor0 dc_key_written0 Pre Ord(YhiD input ctxt s0 k st _ _ bs D dc_st0 Full(proj1(dc_keys0 _ _ Full)))Ev0 Fl0 Live). }
destruct(YjOH Yz6 YjOO YjOP validate_tail e1 Q cut(fun _=>false)YhiC Me1 Same(fun a x r z0 Bad=>ltac:(discriminate))LeavesC 7 q u ltac:(vm_compute;reflexivity)validate_tail_checked Qe1 In Cut Want)as[Done|[(a&x&Bad&_)|(a&x&f&xs&b0&ls0&rt0&Leaf&Ax&Here&En0&_&Px&In0)]];[exact Done|discriminate Bad|].
apply bool_decide_spec in Leaf;subst f.
pose proof(proj1(path_mapped _ _ _ _ Me1 Ax))as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx En0)as Id;change(b0=Yh guestFn_get_code)in Id;subst b0.
destruct(YjOo(set_locals ls0(dec_clock x))q u Cx In0 Want)as(_& ->);exact Px.
Qed.
End Qcy2.
Module Qoj.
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
Import extra.
Import ffi.
Import words alignment.
Import panSem.
Import lemmas.
Import Parameters.
Import SourceSemantics.
Import asm.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Ast HostMemory.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QEH QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qh5 Qawt Qb4T Qawp Qb52 Qb54 QlO Qb3z Qas5 Qatg QCf Qb1Z QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf Qf9 QbKB QEM QbKT QbKI QbKK QbEv QbFE Qb7l QoT Q0l Qca QAw Qww QHK Qb12 QkY QfA QgI QYL QSw QVk QiF Qef Qnj Qha Qkb QiP QdO Qr5 Q6A Qb3D QQf Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QbFV QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qaeg Qarr Qee QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa9 QcH Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QtK QmZ MessageFields QIY QbM QSF QbF Qbp Qat Qhl QR6 QcDX Qmv QcDk QbMK QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx QZJ QarB QbKm Q9K QaT Qa0 Qau ProtectedGlobal QgV QcG QGI Qb4Z Qb53 Qas QbE QbKs QhA QcDi QaZp QaX Qqb Qr7 QiN Qdv QkM QpI Qlc Qap QeG QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qf2 SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qf5 Qb4B Qk2 QbX QEr QaV Qaq QyN QG QeQ QiZ Qdc QT QU QaM QQ Qac Qab Qaf QJ QN Qby Qcxw QSs Qcy1 Qcy2 QcEr QJX QJs QFq Q3u QxM Q8O QoG QbM0 Q1Z QcK Qav Q81 Qb1b Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
  Definition YjOr:=Eval vm_compute in Nat.iter 14 call_step(List.nodup mlstring_eq_dec(ep_callees(Yh guestFn_jset)++ep_callees(Yh guestFn_destroy_storage))).
Definition YjOs(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YjOr.
Lemma YjOt:forallb(YaD Yz6 YjOs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjOu {F} body(e:state 64 F)q u:forallb(excludes_site Yz6 YjOs)(YBP body)=true ->forallb YjOs(ep_callees body)=true ->panSem.code e=Yi ->reached body e q u ->Yz6 q=true ->q=body/\u=e.
Proof.
intros Heads Calls C At Want;destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
assert(X:excludes_site Yz6 YjOs p=true).
{ destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI Yz6 YjOs YjOt e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here). }
rewrite(YaR Yz6 YjOs YjOt p s q u Cs X In)in Want;discriminate Want.
Qed.
Lemma YjOv {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_jset)e q u ->Yz6 q=true ->q=Yh guestFn_jset/\u=e.
Proof. apply YjOu;vm_compute;reflexivity. Qed.
Lemma YjOw {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_destroy_storage)e q u ->Yz6 q=true ->q=Yh guestFn_destroy_storage/\u=e.
Proof. apply YjOu;vm_compute;reflexivity. Qed.
Lemma YjOx {F} body(s t:state 64 F)o:excludes_site YcMz YfrC body=true ->mapped s ->evaluate(body,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ok Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(body,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YfrC(proj1 nonce_avoids_evm)body s(Raise(strlit "EvmErr")ex)v(proj1 Ms)Ok At)as Bad;discriminate Bad.
Qed.
  Definition in_list(l:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(f=g))l.
Lemma YmM {F} l body(e:state 64 F)q u:forallb(YaD(fun p=>Yj2 p body)(in_list l))(functions guestAst)=true ->forallb(excludes_site(fun p=>Yj2 p body)(in_list l))(YBP body)=true ->forallb(in_list l)(ep_callees body)=true ->panSem.code e=Yi ->reached body e q u ->Yj2 q body=true ->q=body/\u=e.
Proof.
intros Ex Heads Calls C At Want;destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
assert(X:excludes_site(fun p=>Yj2 p body)(in_list l)p=true).
{ destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI _ _ Ex e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here). }
pose proof(YaR _ _ Ex p s q u Cs X In)as Y;cbv beta in Y;rewrite Want in Y;discriminate Y.
Qed.
Definition YjQ(q:prog 64):=Nat.iter 14 call_step(List.nodup mlstring_eq_dec(ep_callees q)).
Definition YjOy:=Eval vm_compute in YjQ(Yh guestFn_modify_state_commit).
Local Abbreviation commit_mark:=(fun p=>Yj2 p(Yh guestFn_modify_state_commit)).
Lemma YjOz:forallb(YaD commit_mark(in_list YjOy))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma commit_heads:forallb(excludes_site commit_mark(in_list YjOy))(YBP(Yh guestFn_modify_state_commit))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjP0:forallb(in_list YjOy)(ep_callees(Yh guestFn_modify_state_commit))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjP1:commit_mark(Yh guestFn_modify_state_commit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjP2 {F} (e:state 64 F)u:panSem.code e=Yi ->reached(Yh guestFn_modify_state_commit)e(Yh guestFn_modify_state_commit)u ->u=e.
Proof.
intros C At.
pose proof(YmM YjOy(Yh guestFn_modify_state_commit)e(Yh guestFn_modify_state_commit)u YjOz commit_heads YjP0 C At YjP1)as X.
exact(proj2 X).
Qed.
Definition YjP3:=Eval vm_compute in YjQ(Yh guestFn_get_account).
Lemma YjP4:forallb(YaD commit_mark(in_list YjP3))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_heads:excludes_site commit_mark(in_list YjP3)(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjP5 {F} (e:state 64 F)u:panSem.code e=Yi ->reached(Yh guestFn_get_account)e(Yh guestFn_modify_state_commit)u ->False.
Proof.
intros C At.
pose proof(YaR commit_mark(in_list YjP3)YjP4(Yh guestFn_get_account)e(Yh guestFn_modify_state_commit)u C getter_heads At)as Y.
exact(Bool.diff_true_false(eq_trans(eq_sym YjP1)Y)).
Qed.
Definition Y9F(f:funname):bool:=bool_decide(f=strlit "jset") ||bool_decide(f=strlit "destroy_storage").
Example commit_tree_checked:Yfm(fun a=>false||YmL a)(phrase_tree_check(fun _=>false)Y9F 4)(Yh guestFn_modify_state_commit)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjP6(Ext Kx:word 64->N->Prop)(start depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(en:S0)q u:delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->mapped en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->YbC en log ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached(Yh guestFn_modify_state_commit)en q u ->cut<=clock u+1 ->Yz6 q=true ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u.
Proof.
intros Ctx Men Addr Fit QK JN Pen At Cut Want.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&_&OwnLog&Ord).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
set(root:=Yh guestFn_modify_state_commit)in*.
set(Q:=YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(YjOp Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord Eq Dm Bm). }
assert(Leaves:forall a f xs x b ls rt o z,Y9F f=true ->reached root en a x ->YJ a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(b,call)=(o,z) ->Yah o ->cut<=clock z ->Q call ->Q z).
{ intros a f xs x b ls rt o z Leaf Ax Here Enter call Ev Flow _ Live.
pose proof(Ybz _ en a x _ xs b ls rt Ax Here Enter)as Inside.
pose proof(proj1(path_mapped _ _ _ _ Men Ax))as Cx.
pose proof(path_mapped _ _ _ _ Men Inside)as Mc.
unfold Y9F in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_jset)in Id;subst b.
destruct(YjOx(Yh guestFn_jset)call z o ltac:(vm_compute;reflexivity)Mc Ev Flow)as(v& ->).
pose proof Live as(((_& (Sc&_) &_&_) &_) &_).
pose proof(proj1 Sc)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en call tx(proj1 Men)Inside Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en call key(proj1 Men)Addr Inside)as Ku.
change(Ya call(strlit "key")key)in Ku.
pose proof(Ym2 en call root(Yh guestFn_jset)(or_introl eq_refl)(proj1 Men)Inside)as Bind.
assert(Names:YbC call log).
{ destruct JN as(Jn&Cap);split;rewrite Bind;first[exact Jn|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct Names as(Log&CapG).
exact(Yhk7 root head en call z child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Y1l tab key val v log Men Inside dc_frame0 dc_sub0 Pre Ord OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_floor0 dc_log_written0 Log CapG ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(unfold Y1l;cbn;lia)ltac:(unfold Y1l;cbn;discriminate) (fun N=>False_rect _(proj1 N eq_refl))Slot Fit QK Tab Ku Value Ev Live).
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_destroy_storage)in Id;subst b.
destruct(YjOx(Yh guestFn_destroy_storage)call z o ltac:(vm_compute;reflexivity)Mc Ev Flow)as(v& ->).
pose proof Live as((_&_&StU&_) &_).
destruct(evaluate_invariants _ _ _ _ Ev)as(DmU&_&BmU&_).
exact(Same call z Mc(YSH call z v Mc(YenI call tx fence StU)Ev)DmU BmU Live). }
destruct(YjOH Yz6 YjOO YjOP root en Q cut(fun _=>false)Y9F Men Same(fun a x r z Bad=>ltac:(discriminate))Leaves 4 q u ltac:(vm_compute;reflexivity)commit_tree_checked Pen At Cut Want)as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact Done|discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Men Ax))as Cx.
unfold Y9F in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_jset)in Id;subst b.
destruct(YjOv(set_locals ls(dec_clock x))q u Cx In Want)as(_& ->);exact Px.
- pose proof(Qca.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yh guestFn_destroy_storage)in Id;subst b.
destruct(YjOw(set_locals ls(dec_clock x))q u Cx In Want)as(_& ->);exact Px.
Qed.
End Qoj.
Module Qcy3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import panSem.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel QIS LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1M Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 Qy0 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Quw Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 Qep QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp Qhl QR6 Qgk QaCs QhI QiB Qlc QaMx QZJ QarB Q9K QaT QcK QtK QEM QbIs QhA QpI Qbk ProtectedGlobal Qat Qa9 QgV QcG QJs Qas QcDi QaX Qqb Qr7 QiN Qap QeG QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr Q8O Qav QG QeQ QiZ Qdc QT QU QaM QQ Qac Qab QJ Qae Qad QN Qby QVk QbJZ QcT1 QSs Qcy1 Qmv QyN Q81.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YjP7:forallb(YaD wide_body YjOl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjP8 {F} f(s:state 64 F)xs b ls rt q u:YjOl f=true ->panSem.code s=Yi ->QJ.entry_call s f xs b ls rt ->reached b(set_locals ls(dec_clock s))q u ->wide_body q=false.
Proof.
intros Ok C Enter At.
exact(YaR wide_body YjOl YjP7 b(set_locals ls(dec_clock s))q u C(YeI wide_body YjOl YjP7 s f xs b ls rt C Enter Ok)At).
Qed.
Lemma YjP9 q r:List.In r[Ybpe;first_tail;Ybpd;Ybpc;copy_tail;prefix_byte 0 239;prefix_byte 1 1;prefix_byte 2 0;Ybpb] ->q=r ->wide_body q=true ->False.
Proof.
assert(X:forallb(fun q=>negb(wide_body q))[Ybpe;first_tail;Ybpd;Ybpc;copy_tail;prefix_byte 0 239;prefix_byte 1 1;prefix_byte 2 0;Ybpb]=true)by(vm_compute;reflexivity).
intros J ->Want;pose proof(proj1(forallb_forall _ _)X r J)as Y;cbv beta in Y;rewrite Want in Y;discriminate Y.
Qed.
Lemma YjPA {F} i n(s:state 64 F)q u:reached(prefix_byte i n)s q u ->q=prefix_byte i n.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|unfold prefix_byte in Edge;inversion Edge]. Qed.
Lemma YjPB {F} p(s u:state 64 F):evaluate(p,s)=(None,u) ->evaluate(Seq p panLang.Skip,s)=(None,u).
Proof. intro E;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E;rewrite evaluate_eqn;reflexivity. Qed.
Theorem YjPC {F}(s:state 64 F)hp q u:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached Ybpe s q u ->wide_body q=true ->exists mid,lreach Ybpe s YXC mid/\Ya mid YYA hp/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\ memaddrs mid=memaddrs s/\be mid=be s/\Yeh s mid(w2n hp)23/\reached YXC mid q u.
Proof.
intros M H Max At Want.
pose proof At as At0;unfold Ybpe in At0;destruct(YiP2 _ _ _ _ _ _ _ _ At0)as[Eq|(b&ls&rt&En& [In|(val&z&Alloc&Sh1&Sh2&In)])].
{ exfalso;exact(YjP9 q Ybpe ltac:(cbn[List.In];tauto)Eq Want). }
{ rewrite(YjP8(strlit "alloc")s _ _ _ _ q u ltac:(vm_compute;reflexivity)(proj1 M)En In)in Want;discriminate Want. }
assert(Edge:lchild Ybpe s first_tail(set_var YYA val(set_locals(locals s)z)))by(eapply l_cont;eassumption).
destruct(YejW s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 24)));lia).
set(entry:=set_var YYA(ValWord hp)(set_locals(locals s)z))in*.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Edge)as Lex.
pose proof(Y8 _ _ _ _ Lex)as Path.
assert(Dst:Ya entry YYA hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold first_tail in In;destruct(YiOz _ _ _ _ _ In)as[Eq|[In1|(u0&B0&In1)]].
{ exfalso;exact(YjP9 q first_tail ltac:(cbn[List.In];tauto)Eq Want). }
{ exfalso;exact(YjP9 q(prefix_byte 0 239)ltac:(cbn[List.In];tauto)(YjPA _ _ _ _ _ In1)Want). }
destruct(Yfjf entry u0 hp 0 239 panLang.Skip None(path_mapped _ _ _ _ M Path)Dst ltac:(lia)Room(YjPB _ _ _ B0)I)as(v0&B0' &_&L0&G0&F0).
rewrite B0 in B0';injection B0' as<-.
pose proof(lrs _ _ _ _ _ _ Lex(l_seqr _ _ _ _ B0))as X0;pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ X0))as M0.
assert(D0:Ya u0 YYA hp)by(unfold Ya;rewrite L0;exact Dst).
unfold Ybpd in In1;destruct(YiOz _ _ _ _ _ In1)as[Eq|[In2|(u1&B1&In2)]].
{ exfalso;exact(YjP9 q Ybpd ltac:(cbn[List.In];tauto)Eq Want). }
{ exfalso;exact(YjP9 q(prefix_byte 1 1)ltac:(cbn[List.In];tauto)(YjPA _ _ _ _ _ In2)Want). }
destruct(Yfjf u0 u1 hp 1 1 panLang.Skip None M0 D0 ltac:(lia)Room(YjPB _ _ _ B1)I)as(v1&B1' &_&L1&G1&F1).
rewrite B1 in B1';injection B1' as<-.
pose proof(lrs _ _ _ _ _ _ X0(l_seqr _ _ _ _ B1))as X1;pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ X1))as M1.
assert(D1:Ya u1 YYA hp)by(unfold Ya;rewrite L1;exact D0).
unfold Ybpc in In2;destruct(YiOz _ _ _ _ _ In2)as[Eq|[In3|(u2&B2&In3)]].
{ exfalso;exact(YjP9 q Ybpc ltac:(cbn[List.In];tauto)Eq Want). }
{ exfalso;exact(YjP9 q(prefix_byte 2 0)ltac:(cbn[List.In];tauto)(YjPA _ _ _ _ _ In3)Want). }
destruct(Yfjf u1 u2 hp 2 0 panLang.Skip None M1 D1 ltac:(lia)Room(YjPB _ _ _ B2)I)as(v2&B2' &_&L2&G2&F2).
rewrite B2 in B2';injection B2' as<-.
pose proof(lrs _ _ _ _ _ _ X1(l_seqr _ _ _ _ B2))as X2;pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ X2))as M2.
assert(D2:Ya u2 YYA hp)by(unfold Ya;rewrite L2;exact D1).
unfold copy_tail in In3;destruct(YiOz _ _ _ _ _ In3)as[Eq|[In4|(mid&Copied&In4)]].
{ exfalso;exact(YjP9 q copy_tail ltac:(cbn[List.In];tauto)Eq Want). }
{ exfalso;unfold Ybpb in In4;destruct(YiP3 _ _ _ _ _ _ In4)as[Eq|(bc&lc&rc&Ec&In5)].
- exact(YjP9 q Ybpb ltac:(cbn[List.In];tauto)Eq Want).
- rewrite(YjP8(strlit "memcpy")u2 _ _ _ _ q u ltac:(vm_compute;reflexivity)(proj1 M2)Ec In5)in Want;discriminate Want. }
destruct(Yfjg u2 mid hp M2 D2 Room Copied)as(L&G&Fcopy).
pose proof(lrs _ _ _ _ _ _ X2(l_seqr _ _ _ _ Copied))as X3.
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(Y8 _ _ _ _ X3)as Reached.
exists mid;split;[exact X3|split;[unfold Ya;rewrite L;exact D2|]].
split;[unfold Yn;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact(reached_byte_order _ _ _ _ Reached)|split;[|exact In4]]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qcy3.
Module Qcy4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Base Classical.
Import extra.
Import words.
Import QaM Qac Qa9 Qat Qad Qha QaT Qae QT QN QQ Qap Qaa Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qak QcDp Q7g QbMI QbMH QcT1 QSs Qcy1 Qmv Q81 QajP Qby Qab Qtb QaN Qa4 Qbt QU Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
  Definition YjPD:=[Yh guestFn_increment_nonce;nonce_copy_tail;ProofBatch0117.QcDp.nonce_store;ProofBatch0117.QcDp.nonce_finish;panLang.Return(Const(n2w 0));Y2s;ProofBatch0088.Q7g.copy_a;Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h"));Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h"))) (Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))));Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0)));Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]].
Lemma YjPE q r:List.In r YjPD ->q=r ->Yz6 q=true ->False.
Proof.
assert(X:forallb(fun q=>negb(Yz6 q))YjPD=true)by(vm_compute;reflexivity).
intros J ->Want;pose proof(proj1(forallb_forall _ _)X r J)as Y;cbv beta in Y;rewrite Want in Y;discriminate Y.
Qed.
Lemma YjPF {F} a e(s:state 64 F)q u:reached(Store a e)s q u ->q=Store a e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(x&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Theorem YjPG {F}(s:state 64 F)hp hash q u:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->reached Y2s s q u ->Yz6 q=true ->exists en,reached Y2s s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ table_heap_frame s en hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ (forall a,scratchStart<=w2n a ->memory en a=memory s a) /\reached(Yh guestFn_modify_state_commit)en q u.
Proof.
intros M H Al Fit Hv At Want;pose proof At as At0;unfold Y2s in At0.
destruct(YiOz _ _ _ _ _ At0)as[Eq|[In|(v0&Copy&In)]].
{ exfalso;exact(YjPE q Y2s ltac:(unfold YjPD;cbn[List.In];tauto)Eq Want). }
{ exfalso;destruct(YiP3 _ _ _ _ _ _ In)as[Eq|(b&ls&rt&En&In1)].
- exact(YjPE q ProofBatch0088.Q7g.copy_a ltac:(unfold YjPD;cbn[List.In];tauto)Eq Want).
- rewrite(leaf_free(strlit "acct_copy")s _ _ _ _ q u ltac:(vm_compute;reflexivity)(proj1 M)En In1)in Want;discriminate Want. }
rename v0 into w.
pose proof(reached_child Y2s s _ _ _ _(reached_root _ _)(seq_right_run _ _ s w Copy))as Aw.
destruct(YdbW s w(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya w(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")ProofBatch0088.Q7g.copy_a eq_refl s w None Copy I);exact Hv).
destruct(YiOz _ _ _ _ _ In)as[Eq|[In1|(v&Put&In1)]].
{ exfalso;refine(YjPE q _ _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
{ exfalso;refine(YjPE q _ _(YjPF _ _ _ _ _ In1)Want);unfold YjPD;cbn[List.In];tauto. }
pose proof(reached_child _ _ _ _ _ _ Aw(seq_right_run _ _ _ _ Put))as Av.
assert(Dest:eval w(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybj w _ _ _ Au)).
destruct(ProofBatch0088.QbMH.YfrV w v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yac hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
destruct(YiOz _ _ _ _ _ In1)as[Eq|[In2|(z&_&In2)]].
{ exfalso;refine(YjPE q _ _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
2:{ exfalso;refine(YjPE q _ _(YiP6 _ _ _ _ In2)Want);unfold YjPD;cbn[List.In];tauto. }
destruct(YiP3 _ _ _ _ _ _ In2)as[Eq|(p&ls&sh&Ent&In3)].
{ exfalso;refine(YjPE q _ _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
pose proof(reached_child _ _ _ _ _ _ Av(seq_left_run _ _ v))as Site.
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
eexists;refine(conj Visit(conj _(conj _(conj _(conj _ In3))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Yl4(strlit "addr")ProofBatch0088.Q7g.copy_a eq_refl s w None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3e s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof ProofBatch0088.Q7g.copy_names as All;rewrite forallb_forall in All;exact(YbU key _(YbM key 5)ProofBatch0088.Q7g.copy_a(All key K)s w None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yac hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YjPH {F}(s:state 64 F)q u:mapped s ->reached nonce_body s q u ->Yz6 q=true -> (forall loaded v en,evaluate(getter,en)=(Some(panSem.Return v),loaded) ->reached nonce_body s getter en ->Yj en=Yj s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->clock u+1<=clock loaded ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->exists en,reached nonce_body s getter en/\Yj en=Yj s/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ (reached getter en q u \/exists v loaded pre hp cm,evaluate(getter,en)=(Some(panSem.Return v),loaded) /\clock u+1<=clock loaded/\ Yj pre=Yj loaded/\reached nonce_body s nonce_copy_tail pre/\reached nonce_body s commit cm/\ (forall key,Ya s(strlit "addr")key ->Ya cm(strlit "addr")key) /\ table_heap_frame pre cm hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals cm)key=FLOOKUP(globals pre)key) /\ (forall a,scratchStart<=w2n a ->memory cm a=memory pre a) /\reached commit cm q u).
Proof.
intros Map At Want Position.
pose proof At as At0;rewrite ProofBatch0117.QcDp.YbF2 in At0.
assert(R0:reached nonce_body s(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)s)by(rewrite<-ProofBatch0117.QcDp.YbF2;apply reached_root).
destruct(YiP2 _ _ _ _ _ _ _ _ At0)as[Eq|(b&ls&rt&Enter&In)].
{ exfalso;rewrite<-ProofBatch0117.QcDp.YbF2 in Eq;refine(YjPE q _ _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
pose proof Enter as(vs&Args&Lookup&_).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 ProofBatch0117.QcDp.nonce_callee_bindings)Lookup)as ->.
pose proof(reached_child _ _ _ _ _ _ R0(bound_run _ _ _ _ _ _ _ _ _ Enter))as ReadAt.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 ProofBatch0117.QcDp.nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
exists(set_locals ls(dec_clock s));split;[exact ReadAt|split;[reflexivity|split;[exact Arg|]]].
destruct In as[In|(v&loaded&Ev&Sh1&Sh2&In)];[left;exact In|right].
pose proof(reached_child _ _ _ _ _ _ R0(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Ev Sh1 Sh2))as AtCopy.
pose proof(YjOG Yz6 YjOO YjOP nonce_copy_tail _ q u(proj1(path_mapped _ _ _ _ Map AtCopy))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)In Want)as Late;change(clock u+1<=clock loaded)in Late.
destruct(Position loaded v _ Ev ReadAt eq_refl Arg Late)as(hp&Heap&Align&Cap).
set(before:=set_var(strlit "a")v(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map AtCopy)as Mb.
unfold nonce_copy_tail in In;destruct(YiOz _ _ _ _ _ In)as[Eq|[In1|(copied&Copy&In1)]].
{ exfalso;refine(YjPE q nonce_copy_tail _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
{ exfalso;destruct(YiP3 _ _ _ _ _ _ In1)as[Eq|(b&l&r&En&In2)].
- refine(YjPE q ProofBatch0088.Q7g.copy_a _ Eq Want);unfold YjPD;cbn[List.In];tauto.
- rewrite(leaf_free(strlit "acct_copy")before _ _ _ _ q u ltac:(vm_compute;reflexivity)(proj1 Mb)En In2)in Want;discriminate Want. }
destruct(YdbW before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
destruct(YiOz _ _ _ _ _ In1)as[Eq|[In2|(updated&Store&In2)]].
{ exfalso;subst q;vm_compute in Want;discriminate Want. }
{ exfalso;refine(YjPE q _ _(YjPF _ _ _ _ _ In2)Want);unfold YjPD;cbn[List.In];tauto. }
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YiOz _ _ _ _ _ In2)as[Eq|[In3|(z&_&In3)]].
{ exfalso;refine(YjPE q ProofBatch0117.QcDp.nonce_finish _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
2:{ exfalso;refine(YjPE q _ _(YiP6 _ _ _ _ In3)Want);unfold YjPD;cbn[List.In];tauto. }
destruct(YiP3 _ _ _ _ _ _ In3)as[Eq|(pc&ls' &rt' &Entry&In4)].
{ exfalso;refine(YjPE q _ _ Eq Want);unfold YjPD;cbn[List.In];tauto. }
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 ProofBatch0117.QcDp.nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ ProofBatch0117.QcDp.nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")ProofBatch0117.QcDp.nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ ProofBatch0117.QcDp.nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[ProofBatch0117.QcDp.nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 ProofBatch0117.QcDp.nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(ProofBatch0117.QcDp.nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(ProofBatch0117.QcDp.nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
exists v,loaded,before,hp,(set_locals ls'(dec_clock updated)).
split;[exact Ev|split;[exact Late|split;[reflexivity|split;[exact AtCopy|split;[exact AtCommit|split;[exact CommitArg|split;[|split;[|split;[exact High|exact In4]]]]]]]]].
- eapply(Yd3e before updated);[reflexivity|constructor].
+exact OldPtr.
+unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+rewrite Names;exact Block.
+rewrite Names;exact Tx.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a Below;rewrite Stable by exact Below;exact(Older a Below).
- intros key J;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names;pose proof ProofBatch0117.QcDp.nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 5)ProofBatch0117.QcDp.nonce_copy(Check key J)before copied None(YN _ _(proj1 Map)_ _ AtCopy)Copy).
Qed.
End Qcy4.
Module Qcy5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Base Classical.
Import extra.
Import words.
Import QaM Qa9 Qat Qha QaT Qae QG QT QN QQ Qap Qaa QZ Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qak Qb5 QaY Qaxr Qbb Qbk QcB Qad Qbj Qs0 QbMF Qaxs Q67 Q5C QbMH QJl QcT1 QSs Qcy1 Qcy4 Qb1b Qmv Qby Qab Qa4 QU Qav QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjPI:=match Yh guestFn_set_code with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YjPJ:=match YjPI with Seq _ p=>p|_=>panLang.Skip end.
Definition YjPK:=match YfrU with Seq _ p=>p|_=>panLang.Skip end.
Definition YjPL:=[Yh guestFn_set_code;YjPI;YjPJ;ProofBatch0088.Q67.deposit_hash_statement;YFy;YfrU;YjPK;YfrT;Store(Var Local(strlit "sl"))(Var Local(strlit "code"));Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len"));YfrW].
  Definition code_mark(q:prog 64):bool:=Yz6 q||Yj2 q YiK.
Lemma site_mark q:Yz6 q=true ->code_mark q=true.
Proof. intro H;unfold code_mark;rewrite H;reflexivity. Qed.
Lemma YjPM:forallb(YaD code_mark YjOl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPN {F} f(s:state 64 F)xs b ls rt q u:YjOl f=true ->panSem.code s=Yi ->QJ.entry_call s f xs b ls rt ->reached b(set_locals ls(dec_clock s))q u ->code_mark q=false.
Proof.
intros Ok C Enter At.
exact(YaR code_mark YjOl YjPM b(set_locals ls(dec_clock s))q u C(YeI code_mark YjOl YjPM s f xs b ls rt C Enter Ok)At).
Qed.
Lemma YjPO q r:List.In r YjPL ->q=r ->code_mark q=true ->False.
Proof.
assert(X:forallb(fun q=>negb(code_mark q))YjPL=true)by(vm_compute;reflexivity).
intros J ->Want;pose proof(proj1(forallb_forall _ _)X r J)as Y;cbv beta in Y;rewrite Want in Y;discriminate Y.
Qed.
Lemma YjPP q r:List.In r YjPL ->q=r ->Yz6 q=true ->False.
Proof. intros J E W;exact(YjPO q r J E(site_mark q W)). Qed.
Example set_code_shape:Yh guestFn_set_code=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YjPI.
Proof. reflexivity. Qed.
Example hash_comparison_shape:YjPI=Seq ProofBatch0088.Q67.deposit_hash_statement YjPJ.
Proof. reflexivity. Qed.
Example hash_updates_shape:YjPJ=DecCall(strlit "eq")One(strlit "memeq")(match YjPJ with DecCall _ _ _ xs _=>xs|_=>[]end)YiK.
Proof. reflexivity. Qed.
Theorem YjPQ {F}(s:state 64 F)hp n st pad frontier q u0:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->reached(Yh guestFn_set_code)s q u0 ->code_mark q=true ->exists en,reached(Yh guestFn_set_code)s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ reached YiK en q u0.
Proof.
intros M Ptr Fit Len Scratch Run Want.
pose proof Run as Run0;rewrite set_code_shape in Run0.
assert(R0:reached(Yh guestFn_set_code)s(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YjPI)s)by(rewrite<-set_code_shape;apply reached_root).
destruct(YiP2 _ _ _ _ _ _ _ _ Run0)as[Eq|(body&ls&rt&Enter&In)].
{ exfalso;rewrite<-set_code_shape in Eq;refine(YjPO q _ _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
destruct In as[In|(val&z&Al&Sh1&Sh2&In)].
{ exfalso;rewrite(YjPN(strlit "alloc")s _ _ _ _ q u0 ltac:(vm_compute;reflexivity)(proj1 M)Enter In)in Want;discriminate Want. }
pose proof(reached_child _ _ _ _ _ _ R0(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Al Sh1 Sh2))as At.
pose proof Enter as(vs&Args&Look&_).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
set(c:=set_var(strlit "h")(ValWord hp)(set_locals(locals s)z))in*.
rewrite hash_comparison_shape in In;destruct(YiOz _ _ _ _ _ In)as[Eq|[In1|(u&Hash&In1)]].
{ exfalso;rewrite<-hash_comparison_shape in Eq;refine(YjPO q _ _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
{ exfalso;unfold ProofBatch0088.Q67.deposit_hash_statement,discard in In1;destruct(YiP3 _ _ _ _ _ _ In1)as[Eq|(b1&l1&r1&E1&In2)].
- refine(YjPO q ProofBatch0088.Q67.deposit_hash_statement _ Eq Want);unfold YjPL;cbn[List.In];tauto.
- rewrite(YjPN(strlit "keccak256")c _ _ _ _ q u0 ltac:(vm_compute;reflexivity)(YN _ _(proj1 M)_ _ At)E1 In2)in Want;discriminate Want. }
rewrite hash_comparison_shape in At.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Hash))as Visit.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydh c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu.
rewrite hash_updates_shape in In1,Visit;destruct(YiP2 _ _ _ _ _ _ _ _ In1)as[Eq|(pc&lm&sh&Em&In2)].
{ exfalso;refine(YjPO q YjPJ _(eq_trans Eq(eq_sym hash_updates_shape))Want);unfold YjPL;cbn[List.In];tauto. }
destruct In2 as[In2|(v&mid&Eq&Sh3&Sh4&In2)].
{ exfalso;rewrite(YjPN(strlit "memeq")u _ _ _ _ q u0 ltac:(vm_compute;reflexivity)Cu Em In2)in Want;discriminate Want. }
pose proof(reached_child _ _ _ _ _ _ Visit(continuation_run _ _ _ _ _ _ _ _ _ _ _ Em Eq Sh3 Sh4))as Hit.
pose proof Em as(vs&_&L&_);rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs pc lm sh L(set_locals lm(dec_clock u))mid _ Cu Eq)as Obs.
set(en:=set_var(strlit "eq")v(set_locals(locals u)mid))in*.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k ProofBatch0088.Q67.named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof ProofBatch0088.Q67.hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbU k _(@YbM F k 6)ProofBatch0088.Q67.deposit_hash_statement(All k K)c u None(YN _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
{ intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
{ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity]. }
split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact In2]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfrd c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Theorem YjPR {F}(s:state 64 F)hp tx hash codeptr n q u0:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->reached YFy s q u0 ->Yz6 q=true ->exists en tab,reached YFy s(Yh guestFn_jset)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\ Yl en tx 48=Word tab/\table_heap_frame s en hp(Yac hp(n2w 16)) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a) /\reached(Yh guestFn_jset)en q u0.
Proof.
intros Ms H Fit Ts Hs Code Len Run Want;pose proof(reached_root YFy s)as At.
pose proof Run as Run0;unfold YFy in Run0.
destruct(YiP2 _ _ _ _ _ _ _ _ Run0)as[Eq|(p&ls&sh&Ent&In)].
{ exfalso;refine(YjPP q YFy _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
destruct In as[In|(val&z&Al&Sh1&Sh2&In)].
{ exfalso;rewrite(leaf_free(strlit "alloc")s _ _ _ _ q u0 ltac:(vm_compute;reflexivity)(proj1 Ms)Ent In)in Want;discriminate Want. }
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al Sh1 Sh2))as Start.
pose proof Ent as(args&Args&Look&_).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 16)val(proj1 Ms)eq_refl Al)as(base&P&Size&Hi& -> &Mem&G)end.
change(Yn s base)in P;unfold Yn in H,P;rewrite H in P;injection P as<-;specialize(Size Fit);change(w2n hp+16<=w2n(Yac hp(n2w 16)))in Size.
set(b:=set_var(strlit "sl")(ValWord hp)(set_locals(locals s)z))in*.
assert(Sl:Ya b(strlit "sl")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:Ya b(strlit "code")codeptr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:Ya b(strlit "code_len")n)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
unfold YfrU in In,Start;destruct(YiOz _ _ _ _ _ In)as[Eq|[In1|(w&S0&In1)]].
{ exfalso;refine(YjPP q YfrU _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
{ exfalso;refine(YjPP q _ _(YjPF _ _ _ _ _ In1)Want);unfold YjPL;cbn[List.In];tauto. }
destruct(ProofBatch0088.QbMH.YfrV b w(Var Local(strlit "sl"))(Var Local(strlit "code"))hp codeptr Sl Cb S0)as(Lu&Gu&W0).
assert(Su:Ya w(strlit "sl")hp)by(unfold Ya;rewrite Lu;exact Sl).
assert(Nu:Ya w(strlit "code_len")n)by(unfold Ya;rewrite Lu;exact Nb).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
destruct(YiOz _ _ _ _ _ In1)as[Eq|[In2|(v&S8&In2)]].
{ exfalso;refine(YjPP q YjPK _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
{ exfalso;refine(YjPP q _ _(YjPF _ _ _ _ _ In2)Want);unfold YjPL;cbn[List.In];tauto. }
destruct(ProofBatch0088.QbMH.YfrV w v(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(Ybj _ _ _ _ Su)Nu S8)as(Lv&Gv&W8).
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:Yn v(Yac hp(n2w 16)))by(unfold Yn;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qbb.YbH _ _ _ _ Visit)as D.
pose proof(Qbk.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n Yy)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Hi;lia);change(w2n Yy)with scratchStart in Hi;lia]. }
unfold YfrT in In2,Visit;destruct(YiP3 _ _ _ _ _ _ In2)as[Eq|(pc&env&rt&EntJ&In3)].
{ exfalso;refine(YjPP q YfrT _ Eq Want);unfold YjPL;cbn[List.In];tauto. }
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(YN _ _(proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs&Av&Lk&_);pose proof(Yal v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(YfrS v(strlit "jset")(YeKB 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_&tab&Tab&Tv).
assert(Hv:Ya v(strlit "h")hash).
{ unfold Ya;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:Ya v(strlit "sl")hp)by(unfold Ya;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[YeKB 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as<-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(YeKG v tx 48 tab TvName Tv)as Slot.
eexists;exists tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj(proj2 Slot)(conj _(conj _(conj _ In3)))))))).
- constructor;[exact H|exact Ptr|apply YmB|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with|- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.
End Qcy5.
Module Qcy6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast HostMemory.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Parameters.
Import list rich_list.
Import QcE7 QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QHD QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf Qb1Z QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QEM QbKT QbKI QbKK QbEv QbFE QoT Q0l QAw Qww QHK Qb12 QkY QgI QYL QVk QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa9 QcH Qkt QO5 QBM Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QtK QmZ MessageFields QIY QbM QSF QbF Qbp Qat Qhl QR6 Qmv QH5 Qagw QbKk Qgk QaCs Qa6 QhI QiB QaMx Qah QZJ Qc1 QarB QbKm Q9K QaT Qau Qc7 QRj ProtectedGlobal QgV QcG QJs Qas Qac QhA QcDi QaM QaX Qqb Qr7 QiN QXd QpI Qlc Qae Qap Qaa QeG QaH FrameIterationWork Qab RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr QcDa QcDb Q8O QyN QU QT QN QJ Qad QG QY QQ QeQ QiZ Qai Qdc Qcxw QSs Qcy1 Qcy2 Qcy4 Qoj QcEb QcEt QcK Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Lemma YjPS(Ext Kx:word 64->N->Prop)(start depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)(x y:S0)h0 top:delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->mapped x ->table_heap_frame x y h0 top -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns y.
Proof.
intros Ctx Mx Fm Nm High(Jx&KRx).
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&_&Pre&_&_&Ord).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory y(child+n2w j)%w=memory x(child+n2w j)%w).
{ intros j Jj;apply High.
pose proof dc_frame0 as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia. }
assert(Grow:forall h,Yn x h ->exists top0,Yn y top0/\aligned 3 top0=true/\w2n h<=w2n top0/\w2n top0<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory y a=memory x a).
{ intros h Hh0;rewrite(YwQ _ h h0 Hh0(table_heap_before _ _ _ _ Fm)).
exists top;split;[exact(table_heap_after _ _ _ _ Fm)|split;[exact(table_heap_aligned _ _ _ _ Fm)|split;[exact(proj1(table_heap_span _ _ _ _ Fm))|split;[exact(proj2(table_heap_span _ _ _ _ Fm))|]]]].
intros a _ Ha;exact(table_older_words _ _ _ _ Fm a Ha). }
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
exact(Yhk9 head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Mx Pre Ord dc_arr0 dc_floor0 dc_written0 Grow Names(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)Cw KRx Jx).
Qed.
Lemma YjPT Ext Kx head(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (x:S0):YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->exists hp,Yn x hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Proof. intros(((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)). Qed.
  Lemma YjPU(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(en loaded:S0)v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head(Yh guestFn_get_account)en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),loaded) ->cut<=clock loaded ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns loaded.
Proof.
intros D start U P Ctx Inside K Fit QK Ev Cut Pen.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&_&_&Ord).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(Keys:forall p0 u0,reached Yev st p0 u0 ->FLOOKUP(globals u0)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u0)YaF=Some(ValWord nib))by(intros p0 u0 R;exact(conj(proj1(dc_keys0 p0 u0 R))(proj2(proj2(dc_keys0 p0 u0 R))))).
exact(Yhjh(Yh guestFn_get_account)input ctxt s0 k head en loaded depth after _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key cut(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D dc_depth0 dc_after0 dc_layout0(reached_trans _ _ _ _ _ _ dc_depth_head0 Inside)(reached_trans _ _ _ _ _ _ dc_st_head0 Inside)U P dc_nib0 dc_sponge0 Keys dc_bs0 K Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord Ev I Cut Pen).
Qed.
Theorem YjPV(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(en:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head(Yh guestFn_increment_nonce)en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached(Yh guestFn_increment_nonce)en q u ->cut<=clock u+1 ->Yz6 q=true ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\(q=Yh guestFn_modify_state_commit ->Ya u(strlit "addr")key).
Proof.
intros D start U P Ctx Ren Addr Fit QK Pen At Cut Want.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&_&Pre&_&_&Ord).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Ren))as Men.
set(Q:=YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(Same:forall s z,mapped z ->Yj z=Yj s ->Q s ->Q z).
{ intros s z Mz E;assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact Mz).
exact(YjOp Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord(f_equal(fun x=>(memory x,globals x))E)(f_equal memaddrs E)(f_equal be E)). }
destruct(YjPH en q u Men At Want)as(x&Rx&Ex&Kx0&In).
{ intros loaded v x Ev R E Ka Late.
apply(YjPT Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns).
exact(YjPU Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut x loaded v D U P Ctx(reached_trans _ _ _ _ _ _ Ren R)(Ka key Addr)Fit QK Ev ltac:(lia) (Same en x(path_mapped _ _ _ _ Men R)E Pen)). }
pose proof(Same en x(path_mapped _ _ _ _ Men Rx)Ex Pen)as Px.
destruct In as[In|(v&loaded&pre&hp&cm&Ev&Late&Epre&Rpre&Rcm&Kc&Fm&Nm&High&In)].
- split.
+exact(getter_sites(Yh guestFn_get_account)Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut x q u(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D U P Ctx(reached_trans _ _ _ _ _ _ Ren Rx)(Kx0 key Addr)Fit QK Px In Cut Want).
+intros ->;exfalso;exact(YjP5 x u(proj1(path_mapped _ _ _ _ Men Rx))In).
- pose proof(YjPU Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut x loaded v D U P Ctx(reached_trans _ _ _ _ _ _ Ren Rx)(Kx0 key Addr)Fit QK Ev ltac:(lia)Px)as Pl.
pose proof(path_mapped _ _ _ _ Men Rpre)as Mp.
pose proof(YjPS Ext Kx start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial pre cm _ _ Ctx Mp Fm Nm High(Same loaded pre Mp Epre Pl))as Pc.
pose proof(path_mapped _ _ _ _ Men Rcm)as Mc.
split.
+exact(YjP6 Ext Kx start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut cm q u Ctx Mc(Kc key Addr)Fit QK(dc_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx _ _(reached_trans _ _ _ _ _ _ Ren Rcm))Pc In Cut Want).
+intros ->;rewrite(YjP2 cm u(proj1 Mc)In);exact(Kc key Addr).
Qed.
End Qcy6.
Module Qcy7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast HostMemory.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Parameters.
Import list rich_list.
Import QcE7 QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf Qb1Z QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf Qf9 QbKB QEM QbKT QbKI QbKK QbEv QbFE QoT Q0l QAw Qww QHK Qb12 QkY QgI QYL QVk QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa9 QcH Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QtK QmZ MessageFields QIY QbM QSF QbF Qbp Qat Qhl QR6 QbjT Qmv QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx Qah QZJ QarB QbKm Q9K QaT Qa0 Qau ProtectedGlobal QgV QcG QJs Qas QhA QcDi QaM QaX Qqb Qr7 QiN QkM QXd QpI Qlc QeG QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr QcDa QcDb Qr8 Q8O QyN Qaw QeQ QiZ Qai Qdc Q2c QG QT QN QJ QY QQ Qap QbC Qab QU Qac Qad Qae Qaa QcT1 Qcxw QSs Qcy1 Qcy2 Qcy4 Qcy5 Qoj Qcy6 QcEt QcEr QbMJ Q5C QbMH QJl QbMI QcK Qav Qby Qtb Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition hashed(Kx:word 64->N->Prop)(hp:word 64):word 64->N->Prop:=fun b len=>Kx b len \/(b=hp/\len=32).
Definition YjPW:=Eval vm_compute in YjQ YiK.
Local Abbreviation updates_mark:=(fun p=>Yj2 p YiK).
Lemma YjPX:forallb(YaD updates_mark(in_list YjPW))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPY:forallb(excludes_site updates_mark(in_list YjPW))(YBP YiK)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPZ:forallb(in_list YjPW)(ep_callees YiK)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPa {F} (e:state 64 F)q u:panSem.code e=Yi ->reached YiK e q u ->Yj2 q YiK=true ->q=YiK/\u=e.
Proof. intros C At Want;exact(YmM YjPW YiK e q u YjPX YjPY YjPZ C At Want). Qed.
Definition cache_step:=If YWS YFy panLang.Skip.
Example updates_shape:YiK=Seq cache_step(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Y2s).
Proof. reflexivity. Qed.
Lemma YjPb hp q:aligned 3 hp ->w2n hp+32<=w2n Yy ->YcI hp 32 q ->YD hp 32 q.
Proof.
intros Al Cap(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
Theorem YjPc(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key hp ptr clen:word 64)(cut:N)(en:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head YiK en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->Ya en(strlit "h")hp ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")clen ->w2n hp+32<=w2n Yy ->(forall x,YcI hp 32 x ->YD hp 32 x) ->YQA Ext(hashed Kx hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached YiK en q u ->cut<=clock u+1 ->code_mark q=true ->YQA Ext(hashed Kx hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\(q=Yh guestFn_modify_state_commit ->Ya u(strlit "addr")key) /\(q=YiK ->u=en).
Proof.
intros D start U P Ctx Ren Addr Fit QK Hh Cp Cl CapH Words Pen At Cut Mark.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&_&Pre&_&OwnLog&Ord).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Ren))as Men.
set(K2:=hashed Kx hp)in*.
assert(QK2:forall x,YcI key 20 x ->exists b len,K2 b len/\YD b len x).
{ intros x W0;destruct(QK x W0)as(b1&len1&Kb&C);exists b1,len1;split;[left;exact Kb|exact C]. }
destruct(Yj2 q YiK)eqn:Root.
{ destruct(YjPa en q u(proj1 Men)At Root)as(-> & ->);split;[exact Pen|split;[|reflexivity]].
intros Bad;exfalso.
assert(X:Yj2(Yh guestFn_modify_state_commit)YiK=false)by(vm_compute;reflexivity).
rewrite<-Bad,Root in X;discriminate X. }
assert(Want:Yz6 q=true)by(unfold code_mark in Mark;rewrite Root in Mark;destruct(Yz6 q);[reflexivity|discriminate Mark]).
assert(NotRoot:q=YiK ->u=en)by(intros ->;vm_compute in Root;discriminate Root).
set(Q:=YQA Ext K2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(Same:forall s z,mapped z ->Yj z=Yj s ->Q s ->Q z).
{ intros s z Mz E;assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact Mz).
exact(YjOp Ext K2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord(f_equal(fun x=>(memory x,globals x))E)(f_equal memaddrs E)(f_equal be E)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof Pen as(Jen&_);pose proof(proj1(proj1(proj1(proj2(proj1 Jen)))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
destruct(YjPT Ext K2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en Pen)as(h0&H0&Al0&Cap0).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(StepJ:forall(x:S0)(tab:word 64),reached YiK en(Yh guestFn_jset)x ->table_heap_frame en x h0(Yac h0(n2w 16)) ->(forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x)k0=FLOOKUP(globals en)k0) -> (forall a,w2n Yy<=w2n a ->memory x a=memory en a) ->Q x).
{ intros x tab _ Fm G Hi.
exact(YjPS Ext K2 start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial en x _ _ Ctx Men Fm ltac:(intros k0[<-|[<-|[]]];apply G;discriminate)(fun a A0=>Hi a ltac:(lia))Pen). }
pose proof At as At0;rewrite updates_shape in At0;destruct(YiOz _ _ _ _ _ At0)as[Eq|[In|(mid&Test&In)]].
{ exfalso;rewrite<-updates_shape in Eq;subst q;vm_compute in Root;discriminate Root. }
-   unfold cache_step in In;destruct(YiP0 _ _ _ _ _ _ In)as[Eq|(w&V& [(Nz&In1)|(_&In1)])].
{ exfalso;subst q;vm_compute in Want;discriminate Want. }
2:{ exfalso;rewrite(YiP5 _ _ _ In1)in Want;vm_compute in Want;discriminate Want. }
destruct(YjPR en h0 tx hp ptr clen q u Men H0 Cap0 Ts Hh Cp Cl In1 Want)as(x&tab&Rx&T&K&Val&Slot&Fm&G&Hi&In2).
assert(Rxu:reached YiK en(Yh guestFn_jset)x).
{ assert(R0:reached YiK en cache_step en)by(refine(reached_child _ _ _ _ _ _(reached_root _ _)_);rewrite updates_shape;apply seq_left_run).
exact(reached_trans _ _ _ _ _ _(YjOZ _ _ _ _ _ _ _ R0 V Nz)Rx). }
pose proof(proj1(path_mapped _ _ _ _ Men Rxu))as Cx.
destruct(YjOv x q u Cx In2 Want)as(-> & ->).
split;[exact(StepJ x tab Rxu Fm G Hi)|split;[|exact NotRoot]].
intros Bad;exfalso;assert(X:Yj2(Yh guestFn_jset)(Yh guestFn_modify_state_commit)=false)by(vm_compute;reflexivity).
rewrite Bad in X;vm_compute in X;discriminate X.
-   assert(Next:reached YiK en(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Y2s)mid)by(refine(reached_child _ _ _ _ _ _(reached_root _ _)_);rewrite updates_shape;exact(seq_right_run _ _ _ _ Test)).
pose proof(path_mapped _ _ _ _ Men Next)as Mm.
assert(Pm:Q mid).
{ destruct(YrC _ _ _ _ Test)as[(flag&V&Nz&Install)| ->];[|exact Pen].
destruct(YfrZ en mid h0 tx hp ptr clen Men H0 Cap0 Ts Hh Cp Cl Install)as(x&fin&v&tab&Rx&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(Rxu:reached YiK en(Yh guestFn_jset)x).
{ assert(R0:reached YiK en cache_step en)by(refine(reached_child _ _ _ _ _ _(reached_root _ _)_);rewrite updates_shape;apply seq_left_run).
exact(reached_trans _ _ _ _ _ _(YjOZ _ _ _ _ _ _ _ R0 V Nz)Rx). }
pose proof(StepJ x tab Rxu Fm G Hi)as Px.
destruct(dc_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx _ _(reached_trans _ _ _ _ _ _ Ren Rxu))as(Log&CapG).
apply(Same fin mid Mm Back).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
exact(Yhk7 YiK head en x fin child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns K2 bs pl rows n bo arr tx log buf fence first(Build_record_table 48 32 32 8)tab hp h0 v log Men Rxu dc_frame0 dc_sub0 Pre Ord OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_floor0 dc_log_written0 Log CapG ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)ltac:(cbn;lia)ltac:(cbn;discriminate) (fun N=>False_rect _(proj2 N eq_refl))Slot ltac:(cbn;pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia) (fun q0 W0=>ex_intro _ hp(ex_intro _ 32(conj(or_intror(conj eq_refl eq_refl))(Words q0 W0))))T K Val Ev Px). }
assert(Am:Ya mid(strlit "addr")key)by(unfold Ya;rewrite(Yl4(strlit "addr")cache_step eq_refl _ _ _ Test I);exact Addr).
assert(Hm:Ya mid(strlit "h")hp)by(unfold Ya;rewrite(Yl4(strlit "h")cache_step eq_refl _ _ _ Test I);exact Hh).
destruct(YiP2 _ _ _ _ _ _ _ _ In)as[Eq|(b&ls&rt&Enter&In1)].
{ exfalso;subst q;vm_compute in Want;discriminate Want. }
assert(Lk:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdG mid(strlit "get_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "addr"))(proj1 Mm)Enter Lk eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Am;rewrite Am in V;injection V as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Next ltac:(split;reflexivity)Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Ren Inside)as Rget.
pose proof(Same mid(set_locals ls(dec_clock mid))(path_mapped _ _ _ _ Men Inside)eq_refl Pm)as Pc.
destruct In1 as[In1|(v&z&Ev&Sh1&Sh2&In1)].
{ split;[|split;[intros ->;exfalso;exact(YjP5(set_locals ls(dec_clock mid))u(proj1 Mm)In1)|exact NotRoot]].
exact(getter_sites(Yh guestFn_get_account)Ext K2 input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ q u(Yhi8 _(or_intror(or_introl eq_refl)))get_account_tree_checked D U P Ctx Rget K Fit QK2 Pc In1 Cut Want). }
pose proof(YjOG Yz6 YjOO YjOP Y2s _ q u(proj1(path_mapped _ _ _ _ Men(reached_child _ _ _ _ _ _ Next(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Ev Sh1 Sh2))))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)In1 Want)as Late;change(clock u+1<=clock z)in Late.
pose proof(YjPU Ext K2 input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ z v D U P Ctx Rget K Fit QK2 Ev ltac:(lia)Pc)as Pz.
pose proof(reached_child _ _ _ _ _ _ Next(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Ev Sh1 Sh2))as Rc.
pose proof(path_mapped _ _ _ _ Men Rc)as Mc.
set(c:=set_var(strlit "a")v(set_locals(locals mid)z))in*.
pose proof(Same z c Mc eq_refl Pz)as Pcc.
assert(Hc:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(Ac:Ya c(strlit "addr")key)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Am).
destruct(YjPT Ext K2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns c Pcc)as(h1&H1&Al1&Cap1).
destruct(YjPG c h1 hp q u Mc H1 Al1 Cap1 Hc In1 Want)as(cm&Rcm&Kc&Fm&Nm&Hi&In2).
pose proof(reached_trans _ _ _ _ _ _ Rc Rcm)as Rcu.
pose proof(path_mapped _ _ _ _ Men Rcu)as Mcm.
pose proof(YjPS Ext K2 start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial c cm _ _ Ctx Mc Fm Nm Hi Pcc)as Pcm.
split;[|split;[intros ->;rewrite(YjP2 cm u(proj1 Mcm)In2);exact(Kc key Ac)|exact NotRoot]].
exact(YjP6 Ext K2 start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut cm q u Ctx Mcm(Kc key Ac)Fit QK2(dc_journal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx _ _(reached_trans _ _ _ _ _ _ Ren Rcu))Pcm In2 Cut Want).
Qed.
Theorem YjPd(Ext Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key hp ptr clen:word 64)(cut:N)(en:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head(Yh guestFn_set_code)en ->Ya en(strlit "addr")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")clen ->Yn en hp ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en ->reached(Yh guestFn_set_code)en q u ->cut<=clock u+1 ->code_mark q=true ->YQA Ext(hashed Kx hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\(q=Yh guestFn_modify_state_commit ->Ya u(strlit "addr")key) /\(q=YiK ->Ya u(strlit "h")hp).
Proof.
intros D start U P Ctx Ren Addr Fit QK Cp Cl H Pen At Cut Mark.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&_&Pre&_&_&Ord).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Ren)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Y6j start en M(Yaa _ _ _ D)Rs)as KS.
destruct(YjPT Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en Pen)as(hq&Hq&Al&Cap).
pose proof(YwQ _ hq hp Hq H)as E;subst hq.
destruct(YjPQ en hp clen _ _ _ q u Ms H Cap Cl KS At Mark)as(en1&Visit&Hh&Hc&Loc&Top&Span&Names&Dm&Bm&Keep&In).
pose proof Ctx as Ctx0;destruct Ctx0 as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
pose proof Pen as(Js&KR).
assert(Ate:aligned 3(Yac hp(n2w 32))=true)by exact(YmB _ _).
assert(Band:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en1 a=memory en a)by(intros a Lo Hi;apply Keep;[lia|left;exact Hi]).
pose proof KR as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&_).
pose proof(YwQ _ h1 hp H1 H)as E1;subst h1.
assert(Cw:forall j,j=112 \/j=168 \/j=176 ->memory en1(child+n2w j)%w=memory en(child+n2w j)%w).
{ intros j Jj.
pose proof dc_frame0 as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
apply Keep;rewrite Yq by(destruct Jj as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);[lia|right;lia]. }
assert(Grow:forall h,Yn en h ->exists top,Yn en1 top/\aligned 3 top=true/\w2n h<=w2n top/\w2n top<=w2n Yy/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory en1 a=memory en a).
{ intros h Hh0;rewrite(YwQ _ h hp Hh0 H);exists(Yac hp(n2w 32)).
split;[exact Top|split;[exact Ate|split;[lia|split;[exact(proj2 Span)|exact Band]]]]. }
destruct(Yhk9 head en en1 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Ms Pre Ord dc_arr0 dc_floor0 dc_written0 Grow Names Dm Bm Cw KR Js)as(Je&_).
pose proof(YgqF en en1 bs tx msg fence first hp(Yac hp(n2w 32))_ 32 ltac:(lia)KR(or_introl Pre)H Top Ate ltac:(lia)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm Band)as KRe.
assert(P1:YQA Ext(hashed Kx hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns en1).
{ split;[exact Je|].
refine(Yen en1 bs tx msg fence first _ _ _ KRe).
intros b0 len0[O|[Kb|Hb]];[left;left;exact O|left;right;exact Kb|right;exact Hb]. }
assert(A1:Ya en1(strlit "addr")key)by(unfold Ya;rewrite Loc;[exact Addr|discriminate|discriminate]).
assert(C1:Ya en1(strlit "code")ptr)by(unfold Ya;rewrite Loc;[exact Cp|discriminate|discriminate]).
destruct(YjPc Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp ptr clen cut en1 q u D U P Ctx(reached_trans _ _ _ _ _ _ Ren Visit)A1 Fit QK Hh C1 Hc ltac:(lia)(fun x=>YjPb hp x Al ltac:(lia))P1 In Cut Mark)as(Pu&Cu&Vu).
split;[exact Pu|split;[exact Cu|intro E;rewrite(Vu E);exact Hh]].
Qed.
End Qcy7.
Module Qcy8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import list.
Import pan_commonProps.
Import alignment.
Import Base.
Import words alignment.
Import extra.
Import ffi.
Import panSem.
Import lemmas.
Import Parameters.
Import SourceSemantics.
Import asm.
Import alist.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Ast HostMemory.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 Qb3z QbJX Qb1v Qb1y Qb1r QF4 QbKB QbKT QbKI QbKK QbEv QbFE Qb7l QoT QAw Qww QHK Q6A Qb3D Qb3C Qb3B QQf Qae2 QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qcs QVW Qa9G QF7 Qa3C QbFV QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD3 QbD6 Qaeg Qarr Qee QbDl QbDp QXc Q4G QP5 QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qil QiK Qar5 QjF QBh Qj5 Q1c QaP QK4 QCO MessageFields QIY QbM QSF QbF Qbp QR6 QcDX Qagw QbKk Qgk QaCs QaMx QZJ QarB QbKm Q9K QcG QGI Qb4Z QJs QbKs Qdv QcDa QcDZ QcDt QcEg QcEj QcEv QcEy QcEz Qdx Qf5 QeG QaH FrameIterationWork Qvw PlacedSites RunInvCont SiteEm Qjy Qq3 QiZ Qs9 HandlerFam3 CoreSites2 CoreSites3 QvR QkO QxC QLM QH5 Qow QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU Qaw QLq QMj QfS QLA QFD QEC QMa QaX QhI QbY QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb QOo Qkz QOF QNV QOp QOL QxR QeQ LinRel LinDom QFt QBR Qf9 QJ0 QFE QKJ QLB Qr8 QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qk2 Qke QbX Qkm Qqb Qqf Qbf QD2 QpM QME QC5 QwW Qmz FirstDirectRows QnC Qas Qa6 QEH QiN QTA QjJ QCJ QRY Qwr Qby QCB Qb1K Qb1N Qb1M Qb1c Qdc Qh5 Qawt Qb4T Qawp Qb52 Qb53 Qb54 QlO Q0l QkY QfA QgI QYL QSw QVk QiF Qef Qnj Qai QgV Qkb QiP Qc1 QkM Qa2 Qpy Qdb ProtectedGlobal QMs QKr Qhl QaG QhA Q8O QcDi Qa7 QmZ Qha Qas5 Qatg Qaj QdO QCf Qat QaT Qa9 Qbo QaV Qb12 QaQ Qb1Z Qah Qbe Qr7 Qap QfO Qht QU QsI Qca Qe0 SiteTracker QeS QJ Qaf QXd QaM Qaq QpI QT QQ Qac QN Qab QcH Qau QG Qlc QY QcDJ QbK1 QcDj Qcxx QcT1 Qcxw QSs Qcy1 Qcy2 Qcy3 Qcy5 Qoj Qcy6 Qcy7 QcF0 QcEi QcEh QcDn QcDo QbF9 QcK Qav Q81 Qb1b QbJb QyN QtS Qmv Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Lemma absent {F} l mark body(e:state 64 F)q u:forallb(YaD mark(in_list l))(functions guestAst)=true ->excludes_site mark(in_list l)body=true ->panSem.code e=Yi ->reached body e q u ->mark q=true ->False.
Proof. intros Ex Ok C At Want;pose proof(YaR mark(in_list l)Ex body e q u C Ok At)as Y;rewrite Want in Y;discriminate Y. Qed.
Definition setter_mark:=setter_body.
Definition YjPe:=Eval vm_compute in Nat.iter 14 call_step(List.nodup mlstring_eq_dec(YjOk++YjP3++YjOy++ep_callees(Yh guestFn_account_exists)++ep_callees(Yh guestFn_get_pre_state_account)
++ep_callees(Yh guestFn_set_code)++List.filter(fun f=>negb(bool_decide(f=strlit "set_code")||bool_decide(f=strlit "increment_nonce")))(ep_callees Yjr)++ep_callees(Yh guestFn_validate_authorization_checks))).
Lemma YjPf:forallb(YaD setter_mark(in_list YjPe))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPg {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_set_code)e q u ->setter_mark q=true ->q=Yh guestFn_set_code/\u=e.
Proof.
intros C At Want.
destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
refine(absent YjPe setter_mark p s q u YjPf _ Cs In Want).
assert(Heads:forallb(excludes_site setter_mark(in_list YjPe))(YBP(Yh guestFn_set_code))=true)by(vm_compute;reflexivity).
assert(Calls:forallb(in_list YjPe)(ep_callees(Yh guestFn_set_code))=true)by(vm_compute;reflexivity).
destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI _ _ YjPf e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here).
Qed.
Lemma YjPh {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_increment_nonce)e q u ->setter_mark q=true ->q=Yh guestFn_increment_nonce/\u=e.
Proof.
intros C At Want.
destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
refine(absent YjPe setter_mark p s q u YjPf _ Cs In Want).
assert(Heads:forallb(excludes_site setter_mark(in_list YjPe))(YBP(Yh guestFn_increment_nonce))=true)by(vm_compute;reflexivity).
assert(Calls:forallb(in_list YjPe)(ep_callees(Yh guestFn_increment_nonce))=true)by(vm_compute;reflexivity).
destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI _ _ YjPf e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here).
Qed.
Lemma YjPi q:wide_body q=true ->{Yz6 q=true}+{setter_mark q=true}.
Proof. unfold wide_body,setter_mark;destruct(Yz6 q);cbn[orb];auto. Qed.
Example body_callees_split:forallb(fun f=>in_list YjPe f||bool_decide(f=strlit "set_code") ||bool_decide(f=strlit "increment_nonce"))(ep_callees Yjr)=true.
Proof. vm_compute;reflexivity. Qed.
Example pure_phrases_calm:forallb(fun p=>negb(YmL p) ||excludes_site setter_mark(in_list[])p)(ep_subs Yjr)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPj mark:forallb(YaD mark(in_list[]))(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.
  Lemma YjPk(Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(m:S0):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->lreach Yg9 head Yjr m ->Ya m(strlit "authority")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->let Q:=YQA(fun b len=>b=key/\len=24)Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns in(forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->Q call ->Q t) /\ (forall q s o t,Ybpf q=true ->lreach Yjr m q s ->evaluate(q,s)=(o,t) ->YaX o ->cut<=clock t ->Q s ->Q t).
Proof.
intros D start U P Ctx LexBody Auth Fit QK Q.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&OwnKb&OwnLog&Ord).
destruct Ctx as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ LexBody)as Rm.
pose proof(reached_trans _ _ _ _ _ _ dc_head0 Rm)as RvS.
pose proof(reached_trans _ _ _ _ _ _ dc_depth_head0 Rm)as RDh.
pose proof(reached_trans _ _ _ _ _ _ dc_st_head0 Rm)as Rsth.
pose proof(reached_trans _ _ _ _ _ _ dc_entry_head0 Rm)as Rdel.
assert(Keys:forall p0 u0,reached Yev st p0 u0 ->FLOOKUP(globals u0)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u0)YaF=Some(ValWord nib))by(intros p0 u0 R;exact(conj(proj1(dc_keys0 p0 u0 R))(proj2(proj2(dc_keys0 p0 u0 R))))).
assert(KeysB:forall p0 u0,reached Yev st p0 u0 ->FLOOKUP(globals u0)(strlit "bs")=Some(ValWord bs))by(intros p0 u0 R;exact(proj1(Keys p0 u0 R))).
assert(JNames:forall p u,reached Yjr m p u ->YbC u log)by(intros p u R;exact(dc_journal0 p u(reached_trans _ _ _ _ _ _ Rm R))).
assert(ActiveAll:forall p u,reached Yjr m p u ->YF u child)by(intros p u R;exact(dc_active0 p u(reached_trans _ _ _ _ _ _ Rm R))).
assert(Dist:written<>second)by(intros E;rewrite E in dc_order0;lia).
assert(Writer:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->Q call ->Q t).
{ intros q f xs u b ls rt o t Wf Lex Here Enter call Ev Fin Cut' Live.
pose proof(Y8 _ _ _ _ Lex)as Ru.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ RvS Ru))as Mu.
destruct(YhkI f Wf)as[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
- exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj1 no_selection_calls_in_body)in InA;destruct InA.
- exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj2 no_selection_calls_in_body)in InA;destruct InA.
- exact(Yhjr input ctxt s0 k head m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key cut D dc_depth0 dc_after0 dc_layout0 RDh Rsth U P dc_nib0 dc_sponge0 Keys dc_bs0 Auth Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord q _ xs u b ls rt o t(or_introl eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhjo head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Mu(ActiveAll _ _ Ru)dc_frame0 Own Ord Pre(proj2 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- exact(Yhjo head u t child _ xs b ls rt o written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first Mu(ActiveAll _ _ Ru)dc_frame0 Own Ord Pre(proj1 fee_entries)Enter Ev(proj1 Live)(proj2 Live)).
- assert(KeyU:Ya u(strlit "authority")key).
{ destruct selection_shapes as(_&_&_&_&_&_&_&Keep).
unfold Ya in*;rewrite(YjI _ _ _ _ _ Keep Lex);exact Auth. }
exact(YhkH head head u t ls child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first start q xs b rt o initial key M(Yaa _ _ _ D)dc_head0 dc_has_written0 dc_has_second0 Dist(Yqu _ _ _ _ _ _ LexBody Lex)Here Enter Ev Fin dc_initial0 dc_initial_cap0 KeyU dc_fence0 dc_outside0 Live).
- exact(Yhjr input ctxt s0 k head m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key cut D dc_depth0 dc_after0 dc_layout0 RDh Rsth U P dc_nib0 dc_sponge0 Keys dc_bs0 Auth Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord q _ xs u b ls rt o t(or_intror eq_refl)Lex Here Enter Ev Fin Cut' Live).
- exact(Yhjs input ctxt s0 k head m child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st D dc_st0 Rsth KeysB dc_frame0 dc_sub0 OwnKb dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_floor0 dc_key_written0 Pre Ord q xs u b ls rt o t Lex Here Enter Ev Fin Live).
- exact(YhkG input ctxt s0 k head m entry depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key log cut D dc_depth0 dc_after0 dc_layout0 RDh Rsth dc_code0 Rdel U P dc_nib0 dc_sponge0 Keys dc_bs0 Auth Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord dc_sponge0 OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live).
- exact(YhkC input ctxt s0 k head m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first st bs nib key log cut D dc_depth0 dc_after0 dc_layout0 RDh Rsth U P dc_nib0 dc_sponge0 Keys dc_bs0 Auth Fit QK dc_sub0 dc_frame0 Own Pre dc_arr0 dc_floor0 dc_written0 Ord OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 JNames q xs u b ls rt o t Lex Here Enter Ev Fin Cut' Live). }
split;[exact Writer|].
exact(Yhjq head start m child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first cut M RvS Pre Ord dc_frame0 Own dc_outside0 Writer).
Qed.
Theorem YjPl(Kx:word 64->N->Prop)input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial key:word 64)(cut:N)(m:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->lreach Yg9 head Yjr m ->Ya m(strlit "authority")key ->w2n key+20<=dimword 64 -> (forall x,YcI key 20 x ->exists b len,Kx b len/\YD b len x) ->YQA(fun b len=>b=key/\len=24)Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns m ->reached Yjr m q u ->cut<=clock u+1 ->wide_body q=true -> (Yz6 q=true/\exists K1,YQA(fun b len=>b=key/\len=24)K1 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u) \/ ((q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) /\reached Yg9 head q u/\ YQA(fun b len=>b=key/\len=24)Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\Ya u(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya u(strlit "code")ptr/\Ya u(strlit "code_len")clen)).
Proof.
intros D start U P Ctx LexBody Auth Fit QK Pm At Cut Wide.
destruct(YjPk Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut m D U P Ctx LexBody Auth Fit QK)as(Writer&Buffer).
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(_&_&Own&Pre&_&_&Ord).
set(Ext:=fun b len=>b=key/\len=24)in*.
set(Q:=YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ LexBody)as Rm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Rm))as Mm.
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->Q s ->Q z).
{ intros s z Ms Eq Dm Bm;exact(YjOp Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord Eq Dm Bm). }
  assert(Setter:forall a f xs(v:S0)b ls rt,(f=strlit "set_code" \/f=strlit "increment_nonce") ->lreach Yjr m a v ->YJ a f xs ->QJ.entry_call v f xs b ls rt ->Q(set_locals ls(dec_clock v)) ->reached b(set_locals ls(dec_clock v))q u -> (Yz6 q=true/\exists K1,YQA Ext K1 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u) \/ ((q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) /\reached Yg9 head q u/\Q u/\Ya u(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya u(strlit "code")ptr/\Ya u(strlit "code_len")clen))).
{ intros a f xs v b ls rt Which Lex Here Enter Live In.
pose proof(Y8 _ _ _ _ Lex)as Rv.
pose proof(proj1(path_mapped _ _ _ _ Mm Rv))as Cv.
pose proof(YhiV m v a f xs b ls rt key Cv Which Lex Here Enter Auth)as Addr.
pose proof(reached_trans _ _ _ _ _ _ Rm(Ybz _ _ _ _ _ _ _ _ _ Rv Here Enter))as Rb.
destruct Which as[->| ->].
- destruct(YfVo entry v a xs b ls rt(dc_code _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx) (reached_trans _ _ _ _ _ _(dc_entry_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)(reached_trans _ _ _ _ _ _ Rm Rv))Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
destruct(YjPi q Wide)as[Sq|Tq].
+left;split;[exact Sq|].
destruct(YjPT Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Live)as(hp&H&_).
exists(hashed Kx hp);exact(proj1(YjPd Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp ptr clen cut _ q u D U P Ctx Rb Addr Fit QK Hcode Hlen H Live In Cut(site_mark q Sq))).
+right;destruct(YjPg(set_locals ls(dec_clock v))q u Cv In Tq)as(-> & ->).
split;[left;reflexivity|split;[exact Rb|split;[exact Live|split;[exact Addr|intros _;exists ptr,clen;exact(conj Hcode Hlen)]]]].
- pose proof(Qca.entry_body _ _ _ _ _ _ Cv Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
destruct(YjPi q Wide)as[Sq|Tq].
+left;split;[exact Sq|exists Kx].
exact(proj1(YjPV Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ q u D U P Ctx Rb Addr Fit QK Live In Cut Sq)).
+right;destruct(YjPh(set_locals ls(dec_clock v))q u Cv In Tq)as(-> & ->).
split;[right;reflexivity|split;[exact Rb|split;[exact Live|split;[exact Addr|]]]].
intro Bad;exfalso;assert(X:Yj2(Yh guestFn_increment_nonce)(Yh guestFn_set_code)=false)by(vm_compute;reflexivity).
rewrite Bad in X;vm_compute in X;discriminate X. }
destruct(YjOK wide_body YfJU YjOQ Yjr m Q cut YhiO(fun f=>YLN f||arithmetic_reader 8 f)Mm Same)with(q:=q)(u:=u)as[(Lq&_)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
- intros a s o t Hit Lex Ev Flow Late Ps;unfold YhiO in Hit;apply orb_true_iff in Hit as[Code|Pure].
+exact(Buffer a s o t Code Lex Ev Flow Late Ps).
+pose proof(path_mapped _ _ _ _ Mm(Y8 _ _ _ _ Lex))as Ms;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Pure s t o(proj1 Ms)Ev)Dm Bm Ps).
- intros a f xs v b ls rt o t Hit Lex Here Enter call Ev Flow Late Pc.
apply orb_true_iff in Hit as[Write|Read];[exact(Writer a f xs v b ls rt o t Write Lex Here Enter Ev Flow Late Pc)|].
pose proof(path_mapped _ _ _ _ Mm(Y8 _ _ _ _ Lex))as Mv.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mv)in Look.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
exact(Same call t Mv(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mv)Ev)Dm Bm Pc).
- vm_compute;reflexivity.
- exact valid_body_quote.
- exact Pm.
- exact At.
- exact Cut.
- exact Wide.
- exfalso;subst q;vm_compute in Wide;discriminate Wide.
-   pose proof(Y8 _ _ _ _ Lex)as Rv.
pose proof(path_mapped _ _ _ _ Mm Rv)as Mv.
unfold YhiO in Hit;apply orb_true_iff in Hit as[Code|Pure].
2:{ destruct(YjPi q Wide)as[Sq|Tq];[left;split;[exact Sq|exists Kx;exact(same_site Q Same a v q u Mv In(YjO6 a v q u Mv Pure In)Pv)]|exfalso].
pose proof(proj1(forallb_forall _ _)pure_phrases_calm a(Qca.lreach_sub _ _ _ _ Lex))as Calm;cbv beta in Calm;rewrite Pure in Calm;cbn[negb orb]in Calm.
exact(absent[]setter_mark a v q u(YjPj _)Calm(proj1 Mv)In Tq). }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Rm)Rv)as Rvs.
pose proof(Yfjn start v a(proj1 M)Rvs Code)as ->.
destruct(YjPT Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns v Pv)as(hp&H&Al&Cap).
destruct(YjPC v hp q u Mv H Cap In Wide)as(mid&Site&Dst&Top&Size&Names&Dv&Bv&Cells&In1).
pose proof(Y8 _ _ _ _ Site)as Rmid;pose proof(path_mapped _ _ _ _ Mv Rmid)as Mmid.
pose proof Pv as(((_&Scan&_&_) &_) &_).
assert(ScanM:registered_scan_tables mid bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA mid msg).
{ refine(Yene v mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48 ltac:(lia)ltac:(lia)ltac:(lia)Mv(proj1 Scan)(proj2 Scan)Own H Top(YmB _ _)ltac:(lia)_ Dv Bv _).
- intros k0 InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros c Fitc _;exact(Cells c(or_introl Fitc)). }
assert(Qm:Q mid).
{ exact(Yhjp head v mid child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns Kx bs pl rows n bo arr tx log buf fence first hp Mv Pre Ord(dc_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)H Top Size Cells Names ScanM Dv Bv(dc_outside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)Pv). }
unfold YXC in In1;destruct(YiP3 _ _ _ _ _ _ In1)as[Eq|(b&ls&rt&Enter&In2)].
{ exfalso;subst q;vm_compute in Wide;discriminate Wide. }
exact(Setter YXC(strlit "set_code")_ mid b ls rt(or_introl eq_refl)(Yqu _ _ _ _ _ _ Lex Site)ltac:(split;reflexivity)Enter(Same mid(set_locals ls(dec_clock mid))Mmid eq_refl eq_refl eq_refl Qm)In2).
-   pose proof(Y8 _ _ _ _ Lex)as Rv.
pose proof(path_mapped _ _ _ _ Mm Rv)as Mv.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Rv Here Enter)as Rb.
pose proof(path_mapped _ _ _ _ Mm Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Rm Rb)as RbL.
destruct(bool_decide(f=strlit "set_code"))eqn:Fs.
{ apply bool_decide_spec in Fs;exact(Setter a f xs v b ls rt(or_introl Fs)Lex Here Enter Pv In). }
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Fn.
{ apply bool_decide_spec in Fn;exact(Setter a f xs v b ls rt(or_intror Fn)Lex Here Enter Pv In). }
destruct(YjPi q Wide)as[Sq|Tq].
2:{ exfalso.
pose proof(proj1(forallb_forall _ _)body_callees_split f(Ydqq Yjr a f xs(Qca.lreach_sub _ _ _ _ Lex)Here))as Calm;cbv beta in Calm.
rewrite Fs,Fn,!orb_false_r in Calm.
exact(absent YjPe setter_mark b _ q u YjPf(YeI _ _ YjPf v f xs b ls rt(proj1 Mv)Enter Calm)(proj1 Mb)In Tq). }
left;split;[exact Sq|exists Kx].
apply orb_true_iff in Hit as[Write|Read].
2:{ pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1 Mv)in Look;unfold lookup_code in Look.
cbn[arithmetic_reader]in Read;destruct(FLOOKUP Yi f)as[[ps[b0 sh]]|];[|discriminate Read].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(same_site Q Same b0 _ q u Mb In(reader_site 7 b0 _ q u Mb Read In)Pv). }
pose proof(YjI _ _ _ _ _ valid_body_authority_kept Lex)as Hu.
assert(Hk:Ya v(strlit "authority")key)by(unfold Ya;rewrite Hu;exact Auth).
destruct valid_body_getter_args as(A1&A2);destruct getter_lookups as(L1&L2).
destruct(YhkI f Write)as[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]].
+exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj1 no_selection_calls_in_body)in InA;destruct InA.
+exfalso;pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite(proj2 no_selection_calls_in_body)in InA;destruct InA.
+pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite A1 in InA;destruct InA as[<-|[]].
destruct(YdG v(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mv)Enter L1 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Hk;rewrite Hk in V;injection V as<-.
exact(getter_sites(Yh guestFn_account_exists)Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ q u(or_intror(or_intror(or_intror eq_refl)))account_exists_tree_checked D U P Ctx RbL K Fit QK Pv In Cut Sq).
+exfalso;rewrite(leaf_free(strlit "charge_state_gas")v xs b ls rt q u ltac:(vm_compute;reflexivity)(proj1 Mv)Enter In)in Sq;discriminate Sq.
+exfalso;rewrite(leaf_free(strlit "charge_gas")v xs b ls rt q u ltac:(vm_compute;reflexivity)(proj1 Mv)Enter In)in Sq;discriminate Sq.
+exfalso;rewrite(leaf_free(strlit "htab_set")v xs b ls rt q u ltac:(vm_compute;reflexivity)(proj1 Mv)Enter In)in Sq;discriminate Sq.
+pose proof(Ygi _ _ _ _ _ xs Lex Here)as InA;rewrite A2 in InA;destruct InA as[<-|[]].
destruct(YdG v(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mv)Enter L2 eq_refl eq_refl)as(w& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Hk;rewrite Hk in V;injection V as<-.
exact(getter_sites(Yh guestFn_get_pre_state_account)Ext Kx input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut _ q u(or_intror(or_intror(or_introl eq_refl)))getter_tree_checked D U P Ctx RbL K Fit QK Pv In Cut Sq).
+pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mv)Enter)as Id;change(b=Yh guestFn_get_code)in Id;subst b.
destruct(YjOo(set_locals ls(dec_clock v))q u(proj1 Mv)In Sq)as(_& ->);exact Pv.
+vm_compute in Fs;discriminate Fs.
+vm_compute in Fn;discriminate Fn.
Qed.
End Qcy8.
Module Qcy9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QbFV QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp Qhl QR6 QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx Qah QZJ QarB QbKm Q9K QaT QtK QEM QbIs QhA ProtectedGlobal Qat Qa9 QgV QcG QJs Qas QcDi QaX Qqb Qr7 QiN Qap QeG QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 QxC QaQ Qqf Qbe Qq3 CoreSites3 Qk2 QbX QEr Q8O QeQ QiZ Qai Qdc Qby QVk Qdx Qaj Qf5 Qbf Qdb QyN QU QsI Qe0 SiteTracker QJ QXd QaM QpI Qmv QT QQ Qac QN Qab QG Qlc QY Q9s Qca Qcxy Qcxw QSs Qcy1 Qcy2 Qoj Qcy8 QcF1 QcDf QcK Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition YM8(key:word 64):word 64->N->Prop:=fun b len=>b=key/\len=24.
Definition loop_readers:=Eval vm_compute in Nat.iter 14 call_step(List.nodup mlstring_eq_dec(List.filter(arithmetic_reader 8)(ep_callees Yg9))).
Lemma YjPm:forallb(YaD wide_body(in_list loop_readers))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_callees_split:forallb(fun f=>negb(arithmetic_reader 8 f) ||in_list loop_readers f)(ep_callees Yg9)=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_pure_phrases:forallb(fun p=>negb(YmL p) ||excludes_site wide_body(in_list[])p)(ep_subs Yg9)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPn {F}(e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_validate_authorization_checks)e q u ->setter_mark q=true ->False.
Proof.
intros C At Tq;refine(absent YjPe setter_mark(Yh guestFn_validate_authorization_checks)e q u YjPf _ C At Tq);vm_compute;reflexivity.
Qed.
  Definition YjPo(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)q(u:S0):= (exists mid ls rt,reached Yg9 head YTm mid/\QJ.entry_call mid(strlit "warm_address")[Var Local(strlit "rec")](Yh guestFn_warm_address)ls rt/\ YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns mid/\q=Yh guestFn_warm_address/\u=set_locals ls(dec_clock mid)) \/ (Yz6 q=true/\exists Ext K1,YQA Ext K1 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u) \/ (exists key,(q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) /\key_words key/\YQA(YM8 key)(YM8 key)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\Ya u(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya u(strlit "code")ptr/\Ya u(strlit "code_len")clen)).
Theorem YjJE input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)(cut:N)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head q u ->cut<=clock u+1 ->wide_body q=true ->YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
Proof.
intros D start U P Ctx At Cut Wide.
pose proof(YjOj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ctx)as(OwnBs&OwnTx&Own&Pre&OwnKb&OwnLog&Ord).
pose proof Ctx as Ctx0;destruct Ctx0 as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M dc_head0)as Mh.
set(J:=YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->J s ->J z).
{ intros s z Ms Eq Dm Bm;exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s z Ms Pre Ord Eq Dm Bm). }
assert(Dist:written<>second)by(intros E;rewrite E in dc_order0;lia).
destruct(YjOK wide_body YfJU YjOQ Yg9 head J cut YhiE(fun f=>arithmetic_reader 8 f)Mh Same)with(q:=q)(u:=u)as[(Lq&_)|[(a&v&Hit&Lex&Cv&Jv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Jv&In)]].
- intros a s o t Hit Lex Ev Flow Late Js;unfold YhiE in Hit;apply orb_true_iff in Hit as[Bound|Pure].
+pose proof(YhiF a(Qca.lreach_sub _ _ _ _ Lex)Bound)as ->.
exact(YhkK input ctxt s0 k head depth after entry child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bs pl rows n bo arr tx log buf fence first st bs wsF nib log initial cut D dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 U P dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_sub0 dc_frame0 OwnBs OwnTx Own Pre dc_arr0 dc_floor0 dc_written0 Ord OwnKb dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0(fun hs Lh p0 u0 R=>dc_journal0 p0 u0(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Lh)R))dc_has_written0 dc_has_second0 Dist dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 s o t Lex Ev Flow Late Js).
+pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as Ms;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Pure s t o(proj1 Ms)Ev)Dm Bm Js).
- intros a f xs v b ls rt o t Read Lex Here Enter call Ev Flow Late Jc.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as Mv.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mv)in Look.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
exact(Same call t Mv(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mv)Ev)Dm Bm Jc).
- vm_compute;reflexivity.
- exact site_quote.
- exact dc_joint0.
- exact At.
- exact Cut.
- exact Wide.
- exfalso;subst q;vm_compute in Wide;discriminate Wide.
- pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as Mv.
unfold YhiE in Hit;apply orb_true_iff in Hit as[Bound|Pure].
2:{ exfalso.
pose proof(proj1(forallb_forall _ _)loop_pure_phrases a(Qca.lreach_sub _ _ _ _ Lex))as Calm;cbv beta in Calm;rewrite Pure in Calm;cbn[negb orb]in Calm.
exact(absent[]wide_body a v q u(YjPj _)Calm(proj1 Mv)In Wide). }
pose proof(YhiF a(Qca.lreach_sub _ _ _ _ Lex)Bound)as ->.
destruct(selection_sites input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial cut v q u D U P Ctx Lex Jv In Cut Wide)as[Warm|[(env&key&Renv&Ka&Fit&Jenv&KR&In1)|(m&key&Lm&Ka&Fit&Jm&In1)]].
+left;exact Warm.
+right;left.
pose proof(path_mapped _ _ _ _ Mh Renv)as Menv.
destruct(YjPi q Wide)as[Sq|Tq];[|exfalso;exact(YjPn env q u(proj1 Menv)In1 Tq)].
split;[exact Sq|exists(fun _ _=>False),(YM8 key)].
refine(YjOq(fun _ _=>False)(YM8 key)input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut env q u D U P Ctx Renv Ka _ _(conj Jenv KR)In1 Cut Sq).
*destruct Fit as(F1&_);lia.
*intros x W0;exists key,24;split;[split;reflexivity|exact(proj2 Fit x W0)].
+destruct(YjPl(YM8 key)input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut m q u D U P Ctx Lm Ka)as[(Sq&K1&Pu)|(Which&Rq&Pu&Addr&Code)].
*destruct Fit as(F1&_);lia.
*intros x W0;exists key,24;split;[split;reflexivity|exact(proj2 Fit x W0)].
*exact Jm.
*exact In1.
*exact Cut.
*exact Wide.
*right;left;split;[exact Sq|exists(YM8 key),K1;exact Pu].
*right;right;exists key;exact(conj Which(conj Fit(conj Pu(conj Addr Code)))).
- exfalso.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))as Mv.
pose proof(proj1(forallb_forall _ _)loop_callees_split f(Ydqq Yg9 a f xs(Qca.lreach_sub _ _ _ _ Lex)Here))as Calm;cbv beta in Calm;rewrite Hit in Calm;cbn[negb orb]in Calm.
exact(absent loop_readers wide_body b(set_locals ls(dec_clock v))q u YjPm(YeI _ _ YjPm v f xs b ls rt(proj1 Mv)Enter Calm)(proj1 Mv)In Wide).
Qed.
End Qcy9.
Module QcyA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel QIS LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp QbAR QoL Qhl QR6 QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx QZJ QarB QbKm Q9K QtK QEM QbIs QhA ProtectedGlobal QgV QcG QJs QcDi QaX Qqb Qr7 QiN Qap QeG FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 QxC QaQ Qqf Qbe Qq3 CoreSites3 Qk2 QbX QEr Q8O QeQ QiZ Qdc Qby Qdx QsI Qe0 QaM QpI Qmv Qlc QbJ9 QbLk QyN Qb1Z Qca SiteTracker Qas Qat Qa9 QaT QQ QG QJ QY Qab Qac QU QT QN QdO QcT1 Qcxw QSs Qcy1 Qcxz Qcy9 Qcxv QXd QbLl QbJ5 Q2g QcK QkM QVk Qbd Qr2 Qdg Qaj QaH QaR Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example wide_gate_checks:forallb(cut_entry YfqP wide_body YfqR)(functions guestAst)=true/\YfA YfqP wide_body YfqR YcL=true/\wide_body YkE=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjPp {F}(en u:state 64 F)q:panSem.code en=Yi ->reached YcL en q u ->wide_body q=true ->exists gate,lreach YcL en YkE gate/\reached YkE gate q u.
Proof.
intros C At Wide;destruct wide_gate_checks as(Closed&Init&NotGate);destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
assert(Only:forall p s,reached YcL en p s ->YfqP p=true ->p=YkE/\lreach YcL en p s).
{ intros p s Rp On;pose proof(Yfi7 YfqP en s p Lex C Rp On)as Path.
assert(InQ:In p(filter YfqP(subs YcL)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exact(conj eq_refl Path). }
assert(Bad:YfA YfqP wide_body YfqR q=false).
{ assert(K:YfqP q=false).
{ destruct(YfqP q)eqn:K;[|reflexivity];destruct(Only q u At K)as(Eq&_);rewrite Eq in Wide;rewrite Wide in NotGate;discriminate NotGate. }
destruct q;cbn[YfA];rewrite K,Wide;reflexivity. }
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad At)as(p&gate&On&Pre&Post).
destruct(Only p gate Pre On)as(-> &Path);exists gate;exact(conj Path Post).
Qed.
Definition YjPq:=match YkE with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YjPr:=match YjPq with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YjPs:=match YjPr with Dec _ _ _ p=>p|_=>panLang.Skip end.
Example gate_shape1:YkE=Dec(strlit "auths")One(Yfjj 144)YjPq.
Proof. reflexivity. Qed.
Example gate_shape2:YjPq=Dec(strlit "n")One(Yfjj 152)YjPr.
Proof. reflexivity. Qed.
Example gate_shape3:YjPr=Dec(strlit "i")One(panLang.Const(n2w 0))YjPs.
Proof. reflexivity. Qed.
Example gate_shape4:YjPs=Seq Yg9(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.
Example gate_plain:forallb(fun q=>negb(wide_body q))[YkE;YjPq;YjPr;YjPs;panLang.Return(panLang.Const(n2w 0))]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPt {F}(gate u:state 64 F)q:reached YkE gate q u ->wide_body q=true ->exists head,lreach YkE gate Yg9 head/\Yx head=Yx gate/\ (forall k0,k0=strlit "written" \/k0=strlit "set_for" ->FLOOKUP(locals head)k0=FLOOKUP(locals gate)k0) /\reached Yg9 head q u.
Proof.
intros At Wide;pose proof gate_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&_).
assert(No:forall p,negb(wide_body p)=true ->q<>p)by(intros p N ->;rewrite Wide in N;discriminate N).
rewrite gate_shape1 in At;destruct(YiP1 _ _ _ _ _ _ _ At)as[Eq|(v1&E1&S1&A1)];[rewrite<-gate_shape1 in Eq;destruct(No _ P1 Eq)|].
rewrite gate_shape2 in A1;destruct(YiP1 _ _ _ _ _ _ _ A1)as[Eq|(v2&E2&S2&A2)];[rewrite<-gate_shape2 in Eq;destruct(No _ P2 Eq)|].
rewrite gate_shape3 in A2;destruct(YiP1 _ _ _ _ _ _ _ A2)as[Eq|(v3&E3&S3&A3)];[rewrite<-gate_shape3 in Eq;destruct(No _ P3 Eq)|].
rewrite gate_shape4 in A3;destruct(YiOz _ _ _ _ _ A3)as[Eq|[In1|(m&_&In2)]].
- rewrite<-gate_shape4 in Eq;destruct(No _ P4 Eq).
- exists(set_var(strlit "i")v3(set_var(strlit "n")v2(set_var(strlit "auths")v1 gate))).
split;[|split;[reflexivity|split;[|exact In1]]].
+rewrite gate_shape1;eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|]|]|]|].
*exact(l_dec _ _ _ _ _ _ E1 S1).
*rewrite gate_shape2;exact(l_dec _ _ _ _ _ _ E2 S2).
*rewrite gate_shape3;exact(l_dec _ _ _ _ _ _ E3 S3).
*rewrite gate_shape4;apply l_seql.
+intros k0[->| ->];cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(No _ P5(YiP6 _ _ _ _ In2)).
Qed.
Theorem YjPu input ctxt s0 k(prep depth entry gate:S0)lower q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->lreach YcL entry YkE gate ->reached YkE gate q u ->wide_body q=true ->lower<=clock u ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\lreach YkE gate Yg9 head/\reached Yg9 head q u/\ delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Wide Time.
destruct(YjPt gate u q In Wide)as(head&Ghead&SameH&LocH&Inner).
assert(Two:lower+1+1<=clock prep).
{ pose proof(YjOd prep depth entry q u Step Visit(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)In)Wide);lia. }
destruct(YjO4 input ctxt s0 k prep depth entry gate head lower D U P Pk Env Opened At Two Step Same Visit Pre Ghead SameH LocH)as(st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&Ctx).
exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial.
split;[exact W|split;[exact Sf|split;[exact Ghead|split;[exact Inner|split;[exact Ctx|]]]]].
exact(YjJE input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial(lower+1)q u D U P Ctx Inner ltac:(lia)Wide).
Qed.
Example setters_are_not_sites:Yz6(Yh guestFn_set_code)=false/\Yz6(Yh guestFn_increment_nonce)=false.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YjPv(start depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)q u:mapped start ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached Yg9 head q u ->YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u ->Yz6 q=true ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\exists K1,Y7 u bs tx msg fence first(fun b len=>owns b len \/K1 b len).
Proof.
intros M Ctx At Loc Sq;destruct Loc as[(mid&ls&rt&Rm&Enter&J&_&Eq)|[(_&Ext&K1&Sc)|(key&Which&_)]].
- destruct(YjOj _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)as(_&_&_&Pre0&_&_&Ord).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)Rm))as Mm.
assert(Ju:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u).
{ rewrite Eq;exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns mid(set_locals ls(dec_clock mid))Mm Pre0 Ord eq_refl eq_refl eq_refl J). }
split;[exact Ju|exists(fun _ _=>False)].
refine(Yen u bs tx msg fence first owns _ _(proj1(proj1(proj1(proj2(proj1 Ju)))))).
intros b len[O|[]];exact O.
- split;[|exists K1;exact(proj2 Sc)].
destruct Sc as(((Lay&Rest) &More) &_).
exact(conj(conj(YfpL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u Ext Lay)Rest)More).
- exfalso;destruct setters_are_not_sites as(N1&N2);destruct Which as[Eq|Eq];rewrite Eq in Sq;[rewrite Sq in N1;discriminate N1|rewrite Sq in N2;discriminate N2].
Qed.
End QcyA.
Module QcyB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp QbAR QoL Qhl QR6 QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx QZJ QarB QbKm Q9K QtK QEM QbIs QhA ProtectedGlobal QgV QcG QJs QcDi QaX Qqb Qr7 QiN Qap QeG FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 QxC QaQ Qqf Qbe Qq3 CoreSites3 Qk2 QbX QEr Q8O QeQ QiZ Qdc Qby Qdx QsI Qe0 QaM QpI Qlc QyN SiteTracker QcK Qmv Qas Qat Qa9 QaT QQ QG QJ Qab QT QN QdO QcSp Qcxw QSs Qcy1 Qcy9 Qcxv QcyA QbLk Qca Q2g QVk Qr2 Qdg Qaj QaH Qai Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example readers_are_sites:forallb(fun g=>Yz6(Qca.bodyof g) &&wide_body(Qca.bodyof g))(strlit "get_code"::YfqL)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjPw input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->YiOE lower entry.
Proof.
intros D start U P Pk Env Opened At Step Same Visit gate g u Pre Ins Time Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Site:Yz6(Qca.bodyof g)=true/\wide_body(Qca.bodyof g)=true).
{ assert(I:In g(strlit "get_code"::YfqL))by(destruct Name as[N|N];[right;exact N|left;exact(eq_sym N)]).
pose proof(proj1(forallb_forall _ _)readers_are_sites g I)as X;cbv beta in X;exact(proj1(andb_true_iff _ _)X). }
destruct Site as(Sq&Wide).
destruct(YjPu input ctxt s0 k prep depth entry gate lower _ u D U P Pk Env Opened At Step Same Visit Pre Ins Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&_&Inner&Ctx&Loc).
destruct(YjPv start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial _ u M Ctx Inner Loc Sq)as(J&_).
exists written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns.
split;[exact W|split;[exact Sf|split;[exact(proj1(proj1 J))|]]].
intros _;exact(dc_regions _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx).
Qed.
End QcyB.
Module QcyC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp Qhl QR6 QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx QZJ QarB QbKm Q9K QtK QEM QbIs QhA ProtectedGlobal QgV QcG QJs QcDi QaX QaE Qqb Qr7 QiN Qap QeG FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 QxC QaQ Qqf Qbe Qq3 CoreSites3 Qk2 QbX QEr Q8O QeQ QiZ Qdc Qby Qdx QsI Qe0 QaM QpI Qlc QyN QbLk SiteTracker QcK Qmv Qas Qat Qa9 QaT QG QJ QY Qab Qac QdO QQ QT QN Qcxw QSs Qcy1 Qcy9 Qcxv QcyA QxM Q3u Q2g QVk QXd Qr2 Qdg Qaj QaH QaR Qai Qah QbJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example journal_is_a_site:Yz6(YN0 false)=true/\wide_body(YN0 false)=true/\ Yz6(Yh guestFn_destroy_storage)=true/\wide_body(Yh guestFn_destroy_storage)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjPx input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->forall q u,reached YcL entry q u ->lower<=clock u ->Yz6 q=true ->wide_body q=true ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\reached Yg9 head q u/\YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit q u Ins Time Sq Wide.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At Step)Visit))as Men.
destruct(YjPp entry u q(proj1 Men)Ins Wide)as(gate&Pre&Sub).
destruct(YjPu input ctxt s0 k prep depth entry gate lower _ u D U P Pk Env Opened At Step Same Visit Pre Sub Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&_&_&_&Inner&Ctx&Loc).
destruct(YjPv start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial _ u M Ctx Inner Loc Sq)as(J&_).
exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial.
exact(conj Ctx(conj Inner J)).
Qed.
Theorem YjPy input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->forall u,reached YcL entry(YN0 false)u ->lower<=clock u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Pk Env Opened At Step Same Visit u Ins Time;destruct journal_is_a_site as(Sq&Wide&_).
destruct(YjPx input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit _ u Ins Time Sq Wide)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&Ctx&Inner&J).
destruct(YjOj _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)as(_&_&_&_&_&OwnLog&_).
exists bs,tx,msg,fence,first,owns,log.
split;[exact(proj1(proj1(proj1(proj2(proj1 J)))))|split;[exact OwnLog|]].
exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ u Inner)).
Qed.
Theorem YjPz input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->forall u,reached YcL entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y5g u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit u Ins Time;destruct journal_is_a_site as(_&_&Sq&Wide).
destruct(YjPx input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit _ u Ins Time Sq Wide)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&Ctx&Inner&J).
exact(YenI u tx fence(proj1(proj2(proj2 J)))).
Qed.
End QcyC.
Module QcyD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QbKy QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP Qr5 Qb3D Qae2 QaYQ QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qvr Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qaeg Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp QbAR QoL Qhl QR6 QcDX QH5 Qagw QbKk Qgk QaCs QhI QiB QaMx QZJ QarB QbKm Q9K QtK QEM QbIs QhA ProtectedGlobal QgV QcG QJs QcDi QaX Qqb Qr7 QiN Qap QeG FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 QxC QaQ Qqf Qbe Qq3 CoreSites3 Qk2 QbX QEr Q8O QeQ QiZ Qdc Qby Qdx QsI Qe0 QaM QpI Qlc QbLj QbJ9 QyN QbLk SiteTracker Qca QcK QcF Qmv QKD QQs QaG QdY Qas Qat Qa9 QaT QQ QG QJ Qaf QY Qab Qac QU QT QN QdO QcSp Qcxw QSs Qcy1 Qcy9 Qcxv QcyA QbNI QbNH Q2g Qm6 QVk Qb2 Qbv Qr2 Qdg Qaj QaH Qai Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition YjQ0 {F}(lower:N)(en:state 64 F):=forall gate e,lreach YcL en YkE gate ->reached YkE gate(Yh guestFn_warm_address)e ->lower<=clock e ->exists w d child bs pl rows n bo arr tx log buf ws dir floor(packet stop msg fence first:word 64)owns,Ya gate(strlit "written")w/\Ya gate(strlit "set_for")d/\YdH e child msg/\ Ymn w d bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns e(fun _ _=>False).
Theorem YjQ1 {F}(en:state 64 F)lower:panSem.code en=Yi ->YjQ0 lower en ->YiOF lower en.
Proof.
intros C Cats site u xs b ls rt V Here Enter e Time.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ V)Enter)as Id.
change(b=Yh guestFn_warm_address)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ V Here Enter)as At;fold e in At.
destruct(Yfup en e C At)as(gate&Pre&Sub).
destruct(Cats gate e Pre Sub Time)as(w&d&child&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Handle&Layout).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
destruct(Yfuq e bs tx msg fence first owns child(proj1 Scan)Handle)as(hp&row&H&Cap&Active&Slot&Ready&_).
exists hp,child,row;split;[exact H|split;[exact Cap|split;[exact Active|split;[exact Slot|split;[exact Ready|]]]]].
intros g written second aa dd Pg Path W S Group.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Enter)as Reach.
destruct(Cats g e Pg Reach Time)as(w' &d' &child' &bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &buf' &ws' &dir' &floor' &packet' &stop' &msg' &fence' &first' &owns' &W' &S' &Handle' &Layout').
unfold Ya in W,S,W',S';rewrite W in W';rewrite S in S';injection W' as<-;injection S' as<-.
assert(Pair:Yeq e hp(Yur YnM written)[auth_row written aa;auth_row second dd]).
{ apply(YyO u e hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
pose proof(YfqI e written second bs' pl' rows' n' bo' arr' tx' log' buf' ws' dir' floor' packet' stop' msg' fence' first' owns' _ Layout' hp aa dd H Pair)as Runtime.
destruct(Yfuq e _ _ _ _ _ _ child' Runtime Handle')as(h' &r&H' &_&Active' &Slot' &Ready' &Apart).
unfold YF in Active,Active';rewrite Active in Active';injection Active' as<-.
rewrite Slot in Slot';injection Slot' as Addr.
pose proof(Yba e hp h' row r Ready Ready' Addr)as<-.
intros peer I c len p k Seg Part;exact(Apart c len p k(or_intror(ex_intro _ peer(conj I Seg)))Part).
Qed.
Lemma YjQ2 {F}(s:state 64 F)child msg:YF s child ->Ybi s child msg ->YdH s child msg.
Proof.
intros A(L&_);unfold load_table in L.
destruct(memory s(child+n2w 168)%w)as[a]eqn:Ea;destruct(memory s(msg+n2w 152)%w)as[b]eqn:Eb;cbn[theWord]in L;subst b.
exists a;split;[exact A|split;[exact Ea|exact Eb]].
Qed.
Example warm_is_a_site:Yz6(Yh guestFn_warm_address)=true/\wide_body(Yh guestFn_warm_address)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjQ3 input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->YiOF lower entry.
Proof.
intros D start U P Pk Env Opened At Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At Step)Visit))as Men.
destruct warm_is_a_site as(Sq&Wide).
apply(YjQ1 entry lower(proj1 Men));intros gate e Pre In Time.
destruct(YjPu input ctxt s0 k prep depth entry gate lower _ e D U P Pk Env Opened At Step Same Visit Pre In Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&_&Inner&Ctx&Loc).
destruct(YjPv start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial _ e M Ctx Inner Loc Sq)as(J&_).
exists written,second,child,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns.
split;[exact W|split;[exact Sf|split;[|exact(proj1(proj1 J))]]].
exact(YjQ2 e child msg(dc_active _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ e Inner)(proj1(proj2(proj1(proj2 J))))).
Qed.
End QcyD.
Module QcyE.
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
Import QbES QbBM QbBJ QbBL Q8R QbR5 QZE Q8x QbBr QbBs QbBu QbBz QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QAa Q4J Q17 Q8y QoT QPW QPP QQh QVW Qsx Qhj Qem QG2 QHj Qvr BBJump BBSwap BBPc BBCopy QyS Qb5y Q9X Q9y Qb5z Qb60 Qjc Q2V QRp RunInvCont QLM QLT QLE QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA Qwt QCF Quj QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QBR QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QRY QSu Qum QJ0 LinDom LinRel QbRO QRk Q7l QbRy Qadj QaMp QCJ QzL Qar1 Qx4 QP2 QhD QUo QIY Q4G QEx Q8G QdH QpE QP5 Q0m QCu MessageFields Qwz Q4b QR7 QmD QQi Qkz Qa9G QF7 Qa3C QbFQ QSF Qae2 Qnj Qy0 QV0 QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD3 QbD6 Qarr Qee QbDl QbDp QXc QmZ QE1 QtL QiF QYL Qadc QwK Qgp QbCT QbDO Qfp Qkh Qbu Qil QiK Qar5 QjF QBh Qj5 Qpy QMs QbAR QoL QR6 Qvj QAR QaCv Qg2 Qaci QKr ReachReturning Q1c QK4 QAw ReachKey QAJ QbSU QCO QbSV Qbp QaP QbCQ QbCP Qcs QbCW QbCd BBCall QbCS QbY QbM Qt5 QiP Qhl Qow QOD Qkb FrameIterationWork QUk QgM QeG Qww QKL QNI Qb1H QcD7 QbQv Q6p Qad7 QaN5 Q0u QAi QQt QRa Qch QbKo QS7 QbF Qa2 QJZ QaG Qof QbLt Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QfS QlO QbP1 Qb3z Qha Qas5 Qatg Quw QCf Qw2 QnC QbJX QHK QJ7 Qb1v Qb1y Qb1r Qef QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QpI Q0l Qb12 Qcu QbDC Qa3 QgI Qf0 Ql5 Qr5 Qb3D QZM QH5 Qagw QkH QbKk Qlc QaCs QiB Qjp QhI QaMx QZJ Qc1 QarB QbKm Q9K QtK QEM QbIs QhA QtS Qbk ProtectedGlobal Qmv QgV QJs QcDi QaX Qqb Qr7 QiN SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO Qbr QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qdx Qk2 QEr Q8O QeQ QiZ Qdc QaM QkY QzZ QfF QBz QbX Qap Qgk QmA Qbe QaZ Qd7 QcM QhJ Q85 QaD Qaw Qah Qaz Qa6 QaE QcG Qb3 QaQ QBo QfK QeA QbNT Qby QxM Q9N QcDy QcF2 QcDO QcDH QbQw QbQu QbLI Qlq QcSn QcDE QbJ9 QbLk QyN Qb1Z SiteTracker Qas Qat Qa9 Qae Qaa Qc2 QbO QaT QZ QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QdO Qcxw QSs Qcy1 Qcxz Qcy9 Qcxv QXd Q2g QcK Q7E QkM QVk Qr2 Qdg Qaj QaH Qai Qdv Qcxu Qcy0 QcyA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Theorem YjQ4 input ctxt s0 k prep depth entry gate head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->lower+1+1<=clock prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->lreach YcL entry YkE gate ->lreach YkE gate Yg9 head ->Yx head=Yx gate ->(forall k0,k0=strlit "written" \/k0=strlit "set_for" ->FLOOKUP(locals head)k0=FLOOKUP(locals gate)k0) ->exists st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ YbW bs tx log bo arr floor/\ delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial.
Proof.
intros D start U P OPk CreateEnv Opened At Time2 Step Same Visit Pre Ghead SameH LocH.
pose proof(YjNu _ _ OPk)as Pk.
assert(Time:lower+1<=clock prep)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ D)as Base0.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(reached_trans _ _ _ _ _ _ At Step)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men Visit)as Mc.
pose proof(eq_trans(Yg04 depth entry(proj1 Men)Visit)Same)as SameE.
assert(Warm:Yg49 start(lower+1)).
{ intros sc Rc Ts;destruct(YhkN _ _ Pk sc Rc Ts)as(a1&a2&a3&a4&a5&a6&a7&a8&X&_);exists a1,a2,a3,a4,a5,a6,a7,a8;exact X. }
destruct(Yg41 start prep(proj1 M)At)as(o&ls&rt&child&t&msg&Ro&Enter&Run&Eq&Name).
assert(T:lower<=clock t)by(rewrite Eq in Time;change(lower+1<=clock t)in Time;lia).
pose proof(YY6 _ _ _ Run)as Tick;change(clock t<clock o-1)in Tick.
assert(To:lower+1<=clock o)by lia.
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Lay0).
assert(Lay:opened_child_layout prep child)by(rewrite Eq;exact Lay0).
assert(Cases:Yg40 start(lower+1)).
{ refine(Yg4C start(lower+1)M Base0 U P Warm _).
intros caller m0 Rc T0 N0;exact(CreateEnv caller m0 Rc T0 N0). }
assert(Nonempty:forall env,~YhR o msg env).
{ intros env Empty.
destruct(Yd2H input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg env Name Empty)as(Link&_&_&Env&Zero).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
pose proof Lay0 as(Fr0&Ev0&_).
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Men);apply(Ycr depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
assert(V0:Yl depth child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst SameT:memory depth=memory t);exact Link).
destruct(YfAW depth entry child msg Men Active Cells V0 Visit)as(te&cnt&E&C&Pos).
unfold Yl in E,C,Env,Zero;rewrite(f_equal fst SameT:memory depth=memory t),Env in E;injection E as<-.
rewrite(f_equal fst SameT:memory depth=memory t),Zero in C;injection C as<-;contradiction. }
destruct(Yg3z input ctxt s0 k o msg(lower+1)D U P Ro To Name)as[(env&Empty)|(en&w&Path&Data& [Creation|Call])].
{ exfalso;exact(Nonempty env Empty). }
{ destruct Creation as(Rw&Mw&Pw).
pose proof(proj1(path_mapped _ _ _ _ M Rw))as Cw.
destruct(YjO0 w en o msg Cw Pw Path Mw)as(lw&Ew&Mn&Eo).
assert(Rtc:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(Ep:reached Ycq(set_locals lw(dec_clock w))YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _ Eo _).
exact(continuation_run(strlit "child")One _ _ YaA o Yf3 ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtc)). }
destruct(Opened w o t prep lw ls rt child msg Time2 Ro Enter Run Eq Name Mw Mn Data Ew Ep Rw)as(env& (_&_&Env&Zero) &Link).
pose proof Lay0 as(Fr0&Ev0&_).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Men);apply(Ycr depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth entry child msg Men Active Cells ltac:(unfold Yl in*;rewrite(f_equal fst Same:memory depth=memory prep);exact Link)Visit)as(te&cnt&E&C&Pos).
exfalso;unfold Yl in E,C,Env,Zero;rewrite(f_equal fst Same:memory depth=memory prep)in E,C.
rewrite Env in E;injection E as<-;rewrite Zero in C;injection C as<-;contradiction. }
destruct Call as(sc&e&Rc&Mc0&CE&Me&G&Route&Pw).
assert(Rtw:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(WP:reached(Ysd(strlit "process_message"))w YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Pw Path)_).
exact(continuation_run(strlit "child")One _ _ YaA o Yf3 ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtw)). }
destruct(Yhhs input ctxt s0 k o ls rt t child msg prep e sc w lower D U P(YhkN _ _ Pk)(YhkO _ _ Pk)Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as(_&Fr&_&Root&L152&L160&Act&K112).
pose proof(YjOi input ctxt s0 k o ls rt t child msg prep e sc w lower D U P OPk Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as ScanF.
destruct Root as(b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&a1&a2&_&_&Links).
destruct ScanF as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Sc&Ix&B88&Pk1&Cover&Opk&BsA&ArrF&Jp&StP&RdP&Jord).
assert(JbP:w2n log+YP<=w2n arr+128)by(unfold YjOe in Jord;lia).
assert(Plinks:Yv3 prep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child).
{ split;[|split;[exact Links|exact(conj L152 L160)]].
exact(Yen prep bs tx msg fence first owns _ Cover(proj1 Sc)). }
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
pose proof(YiOA input ctxt s0 k prep depth entry lower D U P Cases At ltac:(lia)Step Same Visit)as Key0.
pose proof(reached_trans _ _ _ _ _ _ Ren Visit)as Rentry.
destruct(Yhha input ctxt s0 k entry gate D Rentry Pre Key0)as(written&second&Base&Order&Pair&W&Sf&H&Fg).
pose proof(path_mapped _ _ _ _ Mc(Y8 _ _ _ _ Pre))as Mg.
pose proof(path_mapped _ _ _ _ Mg(Y8 _ _ _ _ Ghead))as Mh.
assert(DomC:memaddrs entry=memaddrs prep)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be entry=be prep)by exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Step Visit)).
pose proof(Yz2 prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst SameE)(f_equal snd SameE)DomC BeC Own(conj Sc Ix))as ScanC.
assert(Pentry:Yv3 entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)by exact(YfpU prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal snd SameE)DomC BeC(fun a _ _=>f_equal(fun m=>m a)(f_equal fst SameE))Plinks).
pose proof Pair as(top&aa&bb&Ht&Alh&Limh&_).
pose proof(Yhhh entry gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child written top Pentry Fg H Ht Alh Limh Fr)as Pgate.
destruct(YfpH entry gate bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written top owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg Ht Alh Limh)as(Directory&Sep&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate top Base Pair Ht Directory Lookup IndexCover)as InitialLayout.
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Directory)as Sg.
assert(SiteE:reached YcL entry Yg9 head)by exact(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)(Y8 _ _ _ _ Ghead)).
assert(Rhead:reached QG.entry_call start Yg9 head)by exact(reached_trans _ _ _ _ _ _ Rentry SiteE).
assert(ActC:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Act).
assert(Outside:forall a,YjO1 child msg a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pentry)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by exact(Yne _ _ _ HR H);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(YfvA input ctxt s0 k entry D Rentry)as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre0:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
pose proof(Yne _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(EbF:bsF=bs)by(pose proof(proj1(Keys _ _ FromSt))as K0;rewrite Gbs9 in K0;injection K0 as E0;exact(eq_sym E0)).
subst bsF.
destruct(YyF input ctxt s0 k st YcL entry bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y90 key ->reached Yev st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yaf _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
assert(Jcall:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Jp).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH:w2n bs<=w2n Yy)by lia.
pose proof(Yk3 bs BsH)as KLo.
destruct(Yyj start st M Base0 Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
destruct(Ycvj input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bs)by(pose proof(proj1(Keys Yev st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0).
subst bs0.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yev st p0 u ->FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(Scall:storage_before entry tx fence).
{ apply(YFx prep entry tx fence StP DomC);[rewrite(f_equal snd SameE:globals entry=globals prep);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst SameE))]. }
assert(Sgate:storage_before gate tx fence).
{ apply(YFx entry gate tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1 Sg)as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rgate:Ydl gate tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(Yne _ hp0 written Hp0 H)as E0;subst hp0.
apply(YHz entry gate tx written top0(YhkL prep entry tx RdP(f_equal fst SameE)(f_equal snd SameE)DomC BeC)H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jgate:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate).
{ split;[split;[exact InitialLayout|split;[exact(conj Sg Sep)|split;[exact Pair|]]]|exact(conj Pgate(conj Sgate Rgate))].
intros a _;exact(eq_sym(f_equal(fun m=>m a)(f_equal fst SameH))). }
assert(DomH:memaddrs head=memaddrs gate)by(rewrite(proj2 Mh),(proj2 Mg);reflexivity).
pose proof(reached_byte_order _ _ _ _(Y8 _ _ _ _ Ghead))as BeH.
assert(Bounds0:YbW bs tx log bo arr floor)by(unfold YjOe in Jord;unfold YbW;repeat split;lia).
exists st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,msg,fence,first,owns,wsF,nib,top.
split;[exact W|split;[exact Sf|split;[exact Bounds0|constructor]]].
all:try assumption.
- exact(reached_trans _ _ _ _ _ _ FromSt SiteE).
- exact(reached_trans _ _ _ _ _ _ Visit SiteE).
- exact(proj1 Mc).
- intros p0 u0 R0;exact(conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0))).
- intros q u Rq;pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ entry _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ SiteE Rq)))as G0.
unfold YF;rewrite G0;exact ActC.
- intros b0 len[A|(-> & ->)];[exact(Cover b0 len A)|exact Opk].
- lia.
- lia.
- lia.
- lia.
- intros q u R0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt SiteE)R0)as Full.
unfold YbC;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);split;auto.
- unfold Ya in*;rewrite(LocH _(or_introl eq_refl));exact W.
- unfold Ya in*;rewrite(LocH _(or_intror eq_refl));exact Sf.
- lia.
- unfold Yn in*;rewrite(f_equal snd SameH:globals head=globals gate);exact Ht.
- exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate head Mg Pre0 ltac:(lia)SameH DomH BeH Jgate).
Qed.
Theorem YjQ5 input ctxt s0 k(prep depth entry gate:S0)lower q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->lreach YcL entry YkE gate ->reached YkE gate q u ->wide_body q=true ->lower<=clock u ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\lreach YkE gate Yg9 head/\reached Yg9 head q u/\ YbW bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Wide Time.
destruct(YjPt gate u q In Wide)as(head&Ghead&SameH&LocH&Inner).
assert(Two:lower+1+1<=clock prep).
{ pose proof(YjOd prep depth entry q u Step Visit(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)In)Wide);lia. }
destruct(YjQ4 input ctxt s0 k prep depth entry gate head lower D U P Pk Env Opened At Two Step Same Visit Pre Ghead SameH LocH)as(st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&Bounds&Ctx).
exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial.
split;[exact W|split;[exact Sf|split;[exact Ghead|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|]]]]]].
exact(YjJE input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial(lower+1)q u D U P Ctx Inner ltac:(lia)Wide).
Qed.
End QcyE.
Module QcyF.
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
Import QbES QbBM QbBJ QbBL Q8R QbR5 QZE Q8x QbBr QbBs QbBu QbBz QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QAa Q4J Q17 Q8y QoT QPW QPP QQh QVW Qsx Qhj Qem QG2 QHj Qvr BBJump BBSwap BBPc BBCopy QyS Qb5y Q9X Q9y Qb5z Qb60 Qjc Q2V QRp RunInvCont QLM QLT QLE QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA Qwt QCF Quj QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QBR QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QRY QSu Qum QJ0 LinDom LinRel QbRO QRk Q7l QbRy Qadj QaMp QCJ QzL Qar1 Qx4 QP2 QhD QUo QIY Q4G QEx Q8G QdH QpE QP5 Q0m QCu MessageFields Qwz Q4b QR7 QmD QQi Qkz Qa9G QF7 Qa3C QbFQ QSF Qae2 Qnj QaYQ QV0 QPT Qgr QmN Qot Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD3 QbD6 Qaeg Qarr Qee QbDl QbDp QXc QmZ QE1 QtL QiF QYL Qadc QwK Qgp QbCT QbDO Qfp Qkh Qbu Qil QiK Qar5 QjF QBh Qj5 Qpy QMs QbAR QoL QR6 Qvj QAR QaCv Qg2 Qaci QKr ReachReturning Q1c QK4 QAw ReachKey QAJ QbSU QCO QbSV Qbp QaP QbCQ QbCP Qcs QbCW QbCd BBCall QbCS QbY QbM Qt5 QiP Qhl Qow QOD Qkb FrameIterationWork QUk QgM QeG Qww QKL QNI Qb1H QcD7 Qad7 QaN5 Q0u QAi QQt QRa QbKo QbKy QS7 QbF Qa2 QJZ QbLt Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QfS QlO Qb3z Qha Qas5 Qatg QCf QnC QbJX QHK QJ7 Qb1v Qb1y Qb1r Qef QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QpI Q0l Qb12 QbDC Qa3 QgI Qf0 Ql5 QKD Qr5 Qb3D QcDX QH5 Qagw QbKk Qlc QaCs QiB QhI QaMx QZJ QarB QbKm Q9K QtK QEM QbIs QhA ProtectedGlobal Qmv QgV QJs QcDi QaX Qqb Qr7 QiN SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qdx Qk2 QEr Q8O QeQ QiZ Qdc Q2c QaM QkY QzZ QfF QbX Qap Qgk Qbe QaYS QaD Qaw Qah QcG Qb3 QaQ Qby QbJ9 QbLk QyN Qb1Z Qca SiteTracker Qas Qat Qa9 QaT QQ QG QJ QY Qab Qac QU Qad QT QN QdO Qcxw Qcxv QXd QcK QVk Qr2 Qdg Qaj QaH Qai Qdv Qcxu QcyA QbMW QbLz QbMV QbLh Qek QcDT QbP QC9 QJl QSs Qcy1 Qcy6 Qcy5 Qcy7 Qcy9 QcSq QcSr QcyB QcyC QcyD QcyE Qb1b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Theorem YjQ6 {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra dst key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->reached YkE gate(Yh guestFn_jset)u ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->YiOG u dst ->Ycg 32 owns key -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->YiOJ u written second tx dst key.
Proof.
intros M Base Root Prefix W At Layout Target Owned Regions J Geometry hp a d Ptr Pair.
destruct(Yfs9 start en gate u written _ log M Base Root Prefix W At J)as(Names&Old).
exists bs,pl,rows,n,bo,arr,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(Yop owns[auth_row written a;auth_row second d]).
split;[exact(YfsA u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Target|split;[apply YfsB;exact Owned|]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
Lemma word_same(s:S0)i a b:Ya s i a ->Ya s i b ->a=b.
Proof. unfold Ya;intros A B;pose proof(eq_trans(eq_sym A)B)as Same;injection Same as Same;exact Same. Qed.
Lemma YjQ7(Ext Kx:word 64->N->Prop)(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(u:S0):YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/Kx b len)u Ext.
Proof.
intros(((Lay&_) &_) &Run).
destruct Lay as(hp&a&d&X&H&Al&Lim&Gr&Bnd&Pre&Cov&Scan&Ix).
exists hp,a,d,X;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Gr|split;[exact Bnd|split;[exact Pre|split;[|split;[|exact Ix]]]]]]]].
- intros h old fresh warm Hh Bl Tr W Group;apply(Cov h old fresh warm Hh Bl Tr W).
split;[|exact(proj2 Group)].
intros q I;destruct(proj1 Group q I)as(R&Away);split;[exact R|].
intros b len c size O Seg;exact(Away b len c size(or_introl O)Seg).
- exact(Yhhw u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ X Run Scan).
Qed.
Lemma YjQ8(owns Kx:word 64->N->Prop)key:key_words key ->(forall b len,YM8 key b len ->Kx b len) ->Ycg 20(fun b len=>owns b len \/Kx b len)key.
Proof.
intros(Fit&Words)Sub;split;[exact Fit|intros a Qa;exists key,24;split;[right;apply Sub;split;reflexivity|exact(Words a Qa)]].
Qed.
Example mutation_marks:Yz6(Yh guestFn_warm_address)=true/\wide_body(Yh guestFn_set_code)=true/\wide_body(Yh guestFn_increment_nonce)=true/\ Yz6(Yh guestFn_modify_state_commit)=true/\code_mark(Yh guestFn_modify_state_commit)=true/\code_mark(Yh guestFn_jset)=true/\code_mark YiK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example ts_declared:declared_word(strlit "ts")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.
  Definition setter_site start depth prep entry lower(gate:S0)q(e:S0):=exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\reached Yg9 head q e/\ YbW bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\ key_words key/\YQA(YM8 key)(YM8 key)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns e/\Ya e(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya e(strlit "code")ptr/\Ya e(strlit "code_len")clen) /\lower<=clock e.
Lemma setter_sites input ctxt s0 k(prep depth entry gate:S0)lower q e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->lreach YcL entry YkE gate ->reached YkE gate q e -> (q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) ->lower<=clock e ->setter_site start depth prep entry lower gate q e.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Which Time.
destruct mutation_marks as(Mw&Wc&Wn&_);destruct setters_are_not_sites as(Nc&Nn).
assert(Wide:wide_body q=true)by(destruct Which as[Eq|Eq];rewrite Eq;assumption).
assert(Not:Yz6 q=false)by(destruct Which as[Eq|Eq];rewrite Eq;assumption).
destruct(YjQ5 input ctxt s0 k prep depth entry gate lower q e D U P Pk Env Opened At Step Same Visit Pre In Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&_&Inner&Bounds&Ctx&Loc).
destruct Loc as[(mid&ls&rt&_&_&_&Eq&_)|[(Sq&_)|(key&_&Kw&Sc&Ka&Args)]].
- rewrite Eq,Mw in Not;discriminate Not.
- rewrite Sq in Not;discriminate Not.
- exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial,key.
split;[exact W|split;[exact Sf|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|split;[exact Kw|split;[exact Sc|split;[exact Ka|split;[exact Args|exact Time]]]]]]]]].
Qed.
  Lemma YjQ9(Ext Kx:word 64->N->Prop)(start depth prep entry gate st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)wsF nib initial key(x:S0):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL entry ->lreach YcL entry YkE gate ->Ya gate(strlit "written")written ->reached YkE gate(Yh guestFn_modify_state_commit)x ->reached Yg9 head(Yh guestFn_modify_state_commit)x ->YbW bs tx log bo arr floor ->delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->key_words key ->(forall b len,YM8 key b len ->Kx b len) ->YQA Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->Ya x(strlit "addr")key ->Yfr8 x written second.
Proof.
intros M Base Root Pre W Gx Hx Bounds Ctx Kw Sub Sc Ka.
refine(YfsC start entry gate x written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/Kx b len)Ext key M Base Root Pre W Gx(YjQ7 Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x Sc)_ Ka(YjQ8 owns Kx key Kw Sub)_(dc_packet _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)_ Bounds).
- destruct Sc as((_&_&Before&hp&Hp&Rows) &_);split;[exact Before|exists hp;split;[exact Hp|exact(Rows 16(or_introl eq_refl))]].
- intros b len R;left;exact(dc_sub _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx b len R).
- exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ x Hx)).
Qed.
Theorem YjQA input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->YiOQ lower entry.
Proof.
intros D start U P Pk Env Opened At Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ D)as Base;change(base_addr start=n2w sourceBase)in Base.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At Step)Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct mutation_marks as(_&_&_&Mc&Cc&Cj&Cu).
assert(TsWord:YiN start(strlit "ts")).
{ change(YiN s0(strlit "ts"));refine(Y5x(strlit "ts")guestAst _ s0 false _ D ts_declared);discriminate. }
intros gate written second Pre Order W S site f xs Writer Fee Here Other.
assert(Cg:panSem.code gate=Yi)by exact(proj1(path_mapped _ _ _ _ Men(Y8 _ _ _ _ Pre))).
assert(Into:forall u b ls rt,lreach YkE gate site u ->QJ.entry_call u f xs b ls rt ->b=Qca.bodyof f/\reached YkE gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;split;[exact(Qca.entry_body _ _ _ _ _ _(Ydb _ _ _ _ Cg Path)Ent)|].
exact(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
destruct(bool_decide(f=strlit "get_code"))eqn:Code;[exact Logic.I|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account;[intros u b ls rt _ _;exact Logic.I|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
- apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent;destruct(Into u b ls rt Path Ent)as(Eq&Gb).
change(b=Yh guestFn_increment_nonce)in Eq;subst b.
set(e:=set_locals ls(dec_clock u))in*;split;[intros;exact Logic.I|].
intros x X Time _;pose proof(YefX _ _ _ _ X)as Cl.
destruct(setter_sites input ctxt s0 k prep depth entry gate lower _ e D U P Pk Env Opened At Step Same Visit Pre Gb(or_intror eq_refl)ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&W1&S1&Inner&Bounds&Ctx&Kw&Sc&Ka&_&_).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(YjPV(YM8 key)(YM8 key)input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key(lower+1)e _ x D U P Ctx Inner Ka(proj1 Kw) (fun a Qa=>ex_intro _ key(ex_intro _ 24(conj(conj eq_refl eq_refl)(proj2 Kw a Qa))))Sc X ltac:(lia)Mc)as(Sx&Kx1).
exact(YjQ9 _ _ start depth prep entry gate st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key x M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb X) (reached_trans _ _ _ _ _ _ Inner X)Bounds Ctx Kw(fun b len R=>R)Sx(Kx1 eq_refl)).
- pose proof(Yfs7 f Writer Fee Account Other Code Setter Recover Nonce)as Name;subst f.
intros u b ls rt Path Ent;destruct(Into u b ls rt Path Ent)as(Eq&Gb).
change(b=Yh guestFn_set_code)in Eq;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct(Yse _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Pre))Gb)TsWord)as(ts&Ts).
exists ts;split;[exact Ts|].
assert(Sites:lower<=clock e ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\reached Yg9 head(Yh guestFn_set_code)e/\ YbW bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\key_words key/\tx=ts/\aligned 3 hp/\ forall q x,reached(Yh guestFn_set_code)e q x ->lower<=clock x ->code_mark q=true ->YQA(YM8 key)(hashed(YM8 key)hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x/\(q=Yh guestFn_modify_state_commit ->Ya x(strlit "addr")key) /\(q=YiK ->Ya x(strlit "h")hp)).
{ intros Time;destruct(setter_sites input ctxt s0 k prep depth entry gate lower _ e D U P Pk Env Opened At Step Same Visit Pre Gb(or_introl eq_refl)Time)as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&W1&S1&Inner&Bounds&Ctx&Kw&Sc&Ka&Args&_).
destruct(Args eq_refl)as(ptr&clen&Kp&Kl).
pose proof(proj2 Sc)as Run;destruct Run as(hp&old&fresh&warm&Hp&Al&_&_&_&_&_&_&_&T1&_).
exists head,st,child,w1,s1,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial,key,hp.
split;[exact W1|split;[exact S1|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|split;[exact Kw|split;[pose proof(eq_trans(eq_sym T1)Ts)as Sts;injection Sts as Sts;exact Sts|split;[exact Al|]]]]]]]].
intros q x X Tx Mark.
exact(YjPd(YM8 key)(YM8 key)input ctxt s0 k depth prep entry st head child w1 s1 bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp ptr clen(lower+1)e q x D U P Ctx Inner Ka(proj1 Kw) (fun a Qa=>ex_intro _ key(ex_intro _ 24(conj(conj eq_refl eq_refl)(proj2 Kw a Qa))))Kp Kl Hp Sc X ltac:(lia)Mark). }
split;[|split;[intros;exact Logic.I|]].
+intros v x tab hash V Hash X Kh Slot Time _.
pose proof(YefX _ _ _ _ X)as C1;pose proof(YefX _ _ _ _ V)as C2.
destruct(Sites ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&hp&W1&S1&Inner&Bounds&Ctx&Kw&Tx1&Al&Each).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(Each _ v V ltac:(lia)Cu)as(_&_&Hv);specialize(Hv eq_refl).
assert(hash=hp)by exact(word_same _ _ _ _ Hash Hv);subst hash.
pose proof(reached_trans _ _ _ _ _ _ V X)as Vx.
destruct(Each _ x Vx Time Cj)as(Sx&_).
subst ts;refine(YjQ6 start entry gate x written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/hashed(YM8 key)hp b len)(YM8 key)tab hp M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb Vx)(YjQ7 _ _ head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x Sx)_ _ _ _ Bounds).
*destruct Sx as((_&_&_&top&Top&Rows) &_);destruct(Rows 48(or_intror eq_refl))as(row&Cell&Ready).
exists top,row;split;[exact Top|split;[|exact Ready]].
pose proof(eq_trans(eq_sym Cell)Slot)as Same1;injection Same1 as Same1;exact Same1.
*destruct(proj2 Sx)as(top&old&fresh&warm&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Fits hp 32(or_intror(or_intror(conj eq_refl eq_refl))))as(_&_&End).
split;[pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia|].
intros a Qa;exists hp,32;split;[right;right;split;reflexivity|exact(YjPb hp a Al ltac:(lia)Qa)].
*intros b len R;left;exact(dc_sub _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx b len R).
*exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ x(reached_trans _ _ _ _ _ _ Inner Vx))).
+intros x X Time _;pose proof(YefX _ _ _ _ X)as Cl.
destruct(Sites ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&hp&W1&S1&Inner&Bounds&Ctx&Kw&_&_&Each).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(Each _ x X Time Cc)as(Sx&Kx1&_).
exact(YjQ9 _ _ start depth prep entry gate st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key x M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb X) (reached_trans _ _ _ _ _ _ Inner X)Bounds Ctx Kw(fun b len R=>or_introl R)Sx(Kx1 eq_refl)).
Qed.
  Theorem YjQB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->YiOS start lower.
Proof.
intros D start U P OPk Env Opened prep depth entry At Step Same Visit.
pose proof(YjNu _ _ OPk)as Pk.
split;[exact(YjPw input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
split;[exact(YjQA input ctxt s0 k prep depth entry lower D U P OPk Env Opened At Step Same Visit)|].
split;[exact(YjPy input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
split;[exact(YjPz input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
exact(YjQ3 input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit).
Qed.
End QcyF.
Module QcyG.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaa QcK QXH QGS QJ QVV QJm Qx9 QSb.
Import QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QaE Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QnJ QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import QeB Qat QYX.
Import Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD Qd7 QaX Qa5 QZg QmH Qe9 Qhv QkV Qbw QaI QRe.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcxQ QZg Qd7 QcZ QcD Qbv.
    Import Qcxm QcxL Qcwp QcxP Qe9 QmO QnJ QeB QlO Qat Qbk Qcxn QaM Qof QBz Qqg QgE Qcxj Qcxl QT8 Qcxq.
Local Opaque evaluate Yi guestAst.
  Theorem created_message_opened input ctxt s0 k lower(w o t p:S)lw ls rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock p ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->Ya o(strlit "msg")msg ->Ya w(strlit "msg")msg ->Ya(set_locals lw(dec_clock w))(strlit "msg")msg ->Yx o=Yx(set_locals lw(dec_clock w)) ->reached YfG w Ycq(set_locals lw(dec_clock w)) ->reached Ycq(set_locals lw(dec_clock w))YaA p ->reached QG.entry_call start YfG w ->exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcT sc/\lower+1+1<=clock p/\reached YcT sc YaA p/\ reached QG.entry_call start QcZ.creation_body c/\caller_path(Ypy(strlit "process_message"))YfG w QcZ.creation_body c/\ YOF start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall b len,base b len ->wide b len) /\ YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yay p v q ->Yay c v q) /\ (forall a,YD msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\ YbF p msg/\YEo p dir arr tx wide.
Proof.
intros D start U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yas _ _ _ _ EP)as T1.
pose proof(Yas _ _ _ _ WP)as T2.
pose proof(Yas _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yas _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNg input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YR0 input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
destruct(YjNd input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as(wide&Inc&OpenS&Back&Msgs&Keeps).
rewrite<-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
refine(conj Rsc(conj TimeP(conj ToP(conj Rc(conj Path(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj _ _)))))))))))).
{ assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold YbF,load_table in*.
rewrite !Msgs by(unfold YD;rewrite Yq by lia;lia);exact WarmC. }
destruct ReadsC as(parts&records&zones&ix&Frozen&Pieces).
assert(CtoP:reached QcZ.creation_body c YaA p)by exact(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)).
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 Reg)as(hc&_&_&_&Phc&_&HcHi&_&_&FenceMsg&MsgFirst&_).
pose proof(proj1 DirF)as Pf.
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
destruct(YjNj(w2n hf)c p(proj1 Mpc)ltac:(exists hf;exact(conj Pf(conj(N.le_refl _)HfHi)))CtoP)as(top&Ptop&Grow&_).
pose proof(proj1 Reg)as(_&_&_&_&_&_&_&_&TxFence&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(Keep0:forall b len,YeW c hf dir parts records zones b len \/YV ix b len ->forall a,YD b len a ->memory p a=memory c a).
{ intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
apply(Keeps b len a Ow C);destruct C as(C1&C2);lia. }
exists parts,records,zones,ix;split.
- exact(YPL c p dir _ _ _ _ _ hf top Frozen Mpc Pf Ptop Grow(YbH _ _ _ _ CtoP) (reached_byte_order _ _ _ _ CtoP) (YjNk c p(strlit "bal_accounts")ltac:(left;reflexivity) (proj1 Mpc)CtoP) (YjNk c p(Yag false)ltac:(right;left;reflexivity) (proj1 Mpc)CtoP)Keep0).
- intros b len(h0&Ph0&Pc).
assert(Pe:frozen_piece c dir parts records zones ix b len).
{ exists hf;split;[exact Pf|destruct Pc as[J1|I];[left|now right]].
exact(YxF c p hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b len J1). }
destruct(Pieces b len Pe)as(Ow&Lo&Hi&Out).
split;[exact(Inc b len Ow)|split;[exact Lo|split;[exact Hi|]]].
intros w0 q0 Lv;exact(Out w0 q0(Back w0 q0 Lv)).
Qed.
  Theorem opened_creation_empty input ctxt s0 k lower(w o t p:S)lw ls rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock p ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->Ya o(strlit "msg")msg ->Ya w(strlit "msg")msg ->Ya(set_locals lw(dec_clock w))(strlit "msg")msg ->Yx o=Yx(set_locals lw(dec_clock w)) ->reached YfG w Ycq(set_locals lw(dec_clock w)) ->reached Ycq(set_locals lw(dec_clock w))YaA p ->reached QG.entry_call start YfG w ->exists env,YhR p msg env/\Yl p child 112=Word msg.
Proof.
intros D start U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt child msg D U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&_&_&Entry&_&OpenS&_).
destruct Entry as(_&_&_&_&_&_&_&_&_&_&_& (_&_&Env1&_) &_).
destruct OpenS as(_&_& (_&Link&_) &_&_& (Env0&Empty&_) &_).
destruct Env1 as((Bound&Gap&_) &_).
exists fence;exact(conj(conj Bound(conj Gap(conj Env0 Empty)))Link).
Qed.
End QcyG.
Module QcyH.
Import QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qcpi QcJ.
  End QcyH.
Module QcyI.
Import QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qcpi QFN QcJ Qcxu QcyF QcyG.
Theorem YjQC input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YjAX(set_clock k s0).
Proof.
intros D cut U P Create Prior Systems Txs Limit.
refine(YjQB input ctxt s0 k(cut+1)D U P(YjNw input ctxt s0 k(cut+1)D U P Prior)Create _).
intros w o t p lw ls rt child msg.
exact(opened_creation_empty input ctxt s0 k(cut+1)w o t p lw ls rt child msg D U P Systems Txs Prior).
Qed.
End QcyI.
Module QcyJ.
Import QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qcpi QcJ.
End QcyJ.
Module QcyK.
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
Import QG Qai Qck QJ Qaf QT QN Qah Qap QaH QaG Qab Qa3 FrameIterationWork.
Import QaP Qbp Qj5 Qzg Qij QiB Qaa Qam QQ QaK QaO.
Import Q2A QeW QdU QbF ProtectedGlobal QaX Qao Qay Qdg.
Import lemmas.
Import QAw QN QT Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ Qaa Qab Qap QaK.
Import ProtectedGlobal Qam QQ.
Import Parameters.
Import Qa5A Qdg Qao Qay QbF Qdx Q2A QeW QazS Qee QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrj QcTS.
Theorem YjQD input ctxt s0 k lower x ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQS start lower ->reached QG.entry_call start Ycj x ->YF x ev ->lower<=clock x ->YiPf x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YbeP start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(YbeQ start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeYs input ctxt s0 k lower s D U P Site ltac:(lia))as(child&rec&Fr&Lo&Gap& ((Ev&R&Empty&Stack) &_) &Buf0).
assert(Buf:YiPf s child)by exact Buf0.
pose proof(YMm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybr _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YF in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbT _ _ _ _ _ _(YdQ z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:YiPf post child).
{ destruct(Yaz YA preparation s)as(j&W).
destruct(YDx s post j(YN _ _(proj1 M)_ _ Site)Run W)as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(YiPg s post child Same Buf).
- apply(YiPg last post child End).
apply(YiPh en last child).
+intros i I;apply(YiQT input ctxt s0 k lower YfAM(fun ev a H=>or_intror H)D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(YiPg s en child Same Buf). }
apply(YiPh z x child);[ |exact(YiPg post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold Yn8 in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcyK.
Module QcyL.
Import QcT5 QcTQ QcTR.
Import Qag Qca Qj5 Qaa QnN Qn2 QaV QbF QaH Qf5 QmV QY Qng QZ QT Qap QlX Qai Qna Qaf QJ Qab QN QG Qip QiH Qil QiK QeW Qj9 QiX QmD QjF QcS.
Import Base.
Import QT QbF Qai Qaf QJ QY QN QG QZ Qap QjF QcK QcS.
Import extra.
Import Qab QeW QiH Q17 Qaa Q0u QcK QY QyN QHK Qag Qa7 QcS.
Import ffi.
Import lemmas.
Import QAw Qww Qa7 Qa3.
Import ProtectedGlobal.
Import Qaf Qag QbX QG QfF.
Import QiB Qdx QaV Qf5 QY QAR QcTJ QiH Qa2 Qge Qai.
Import QT QN QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qag ProtectedGlobal QY.
Import QZ Qaa QaV Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qai Qbp QG Qaf QaP Qa3.
Import SourceSemantics.
Import QbF.
Import SiteTracker.
Import QiK QjF QbWz QZ QT Qag Qil Qap QbCE QaV Qf5 QbC7 Q8R QiX Qaf QJ Qab Qdx QY QN QG Qbtt Qbtn Qaa Qge Qa2 QlX QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qag Qap QG QY Qk2 QVF QbC7 QbC8 QbC9 QbCA QbCB QbCC Qbtn Qbto Qbtp Qbtq Qbtr Qbts.
Import Qf5 QaQ Qq3 SiteEm QaV QJ Qaf QN QT Qca.
Import Qbtz QcoL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcoR Quf.
Local Opaque evaluate Yi guestAst.
Theorem YjQE input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y3d start cut ->Yit start cut ->Yj1J start cut.
Proof.
intros D start U P Setters Auth Sites x en fin r ev rec gas At Time Site Frame Geo Credit _ _ End Run TimeFin _.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Record&Floor).
pose proof Credit as((Evx&Curx&_) &Bound).
pose proof(proj1 Root)as E1;pose proof(proj1(proj2 Root))as E2.
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
pose proof Record as(FLo&Room&_);change scratchEnd with 2965299200 in Room;change(scratchStart<=w2n ev)in FLo.
assert(Re:Yre en ev rec)by(change(Yre(Yj en)ev rec);rewrite Frame;exact Root).
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Me:memory en=memory x)by exact(f_equal(@memory _ _)Frame).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;lia).
assert(Slots:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i[->| ->];apply Yq;lia).
assert(Flow:Yah r)by exact End.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
assert(Both:Yre fin ev rec/\spendable fin ev<=spendable en ev).
{ destruct(classic(YiP en msg))as[Quiet|Busy].
- split;[|exact(YhAA input ctxt s0 k en ev msg r fin D Site(proj1 Re)Record Ptr Quiet Run Flow)].
destruct(YczM en fin r Ce Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yl;rewrite(YfXc input ctxt s0 k en ev msg(rec+n2w 16)%w r fin D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
- destruct(YiQP input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Record Floor Gap Run End TimeFin Ptr Busy). }
split.
+exact(YfRx input ctxt s0 k cut x en r fin ev rec D U P FreshEn Time At Site Frame Root Record Floor Gap Run End TimeFin Scopes(Y5R(rec+n2w 16)%w ltac:(lia))).
+destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(B:forall i,i=64 \/i=192 ->Ybw fin ev i<=Ybw en ev i).
{ intros i Which;pose proof(Slots i Which)as Si.
refine(Yj1V input ctxt s0 k en fin r ev(rec+n2w 16)%w(ev+n2w i)%w cut D Site(proj1 Re)Record FreshEn ltac:(lia)ltac:(lia)ltac:(lia)Run Flow TimeFin _ _).
- intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:YeK(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
- intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact(proj1 Re). }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=Yia)by(rewrite(Qca.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yh9y input ctxt s0 k site y args ls rt ev(ev+n2w i)%w o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Record ltac:(lia) (ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))). }
destruct Both as(Single&Pay);split.
- exact(proj1(proj1(QiH.YbNQ fin ev rec)Single)).
- refine(N.le_trans _ _ _ Pay _);unfold spendable,Ybw,Yl in*;rewrite Me;exact Bound.
Qed.
End QcyL.
Module QcyM.
Import QcTO.
Import Base.
Import extra.
Import QZ QT Qch Qj5 Qil QiK Qah QnN QmD Qn2 QaV QQ QbF QaH Qdg Qac Qai Qbr QmV QjF Qna Qaf QeW QJ Qab QY QN QG Qng Qak.
Import HostMemory.
Import BBCopy Qaw Qah QQ Qai QN QG.
Import Parameters SourceSemantics.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qv7 Qaj Qap QbJO QY QJ Qaq Qaf QG QbFD QQ QN QT QbFE Qac Qaw Qah Qak Qdg QZ QPj QF4 Qar Q4J Q17 Qch QaH Qai QcK Q0u QHK QyN.
Import panSem.
Import Qbr QJ Qab QY Qaf QN QT QbK QQ Qaq Qak QyN QvI QiB Qac Qdx Qap Qdg Qch.
Import asm.
Import Qig QY Qah Qaw.
Import SourceSemantics Parameters.
Import QPj Qv7 QyN Q0u QHK.
Import ffi.
Import lemmas.
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr QQ Qaj Qab QvI QaH Qaf QG Qah Qak QbK Qaq QaV QbX.
Import list.
Import Qar QG QfF Qap QaH.
Import QiB Qdx QbK QaV Qaq QY QAR Qdg QcTJ Qac QvI Qa2 QS8 Qacg Qcy Qai QcTL Qaw QgV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbr QvI QbK Qaj QQ QT Qdx Qdg QN QJ Qab Qac Qaf Qak QZ.
Import SourceSemantics.
Import QcT9 QcTD QcTE QcTC QcTF Qv7 QPj Qig QQ QG Qab Qac QY Qah Qaw Qch Qaq Qcy QcTM QcTA QeW QyW Qai Qar QcTN QcT5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjQF(start:state 64 HostMemory.HostMemory)lower cap:=forall prep en fin ev rec msg gas rv,gas<=cap ->reached QG.entry_call start preparation prep ->lower<=clock prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->reached preparation prep Ya4 en ->Yx en=Yx prep ->reached QG.entry_call start Ya4 en ->lower<=clock en ->Ykn ev rec[] ->scratchStart<=w2n rec ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->QvI.root_credit en ev rec gas ->evaluate(Ya4,en)=(Some(panSem.Return rv),fin) ->QvI.root_credit fin ev rec gas.
  Theorem YjQG input ctxt s0 k en ev rec msg cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ en ->reached QG.entry_call start Ya4 en ->Ykn ev rec[] ->scratchStart<=w2n rec ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec cap ->YiQA en ev rec cap -> (forall st r z,reached Ya4 en YaN st ->evaluate(YaN,st)=(r,z) ->Yah r ->YiPy st ev rec) ->Yez Ya4 en(fun s=>root_credit s ev rec cap)Ya4.
Proof.
intros D start Arena Root Geo Low Link Ext Credit(Delegate&Keep)Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
assert(Cells:Yer ev).
{ apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me(proj1 Geo));[lia|reflexivity|lia|reflexivity]. }
pose proof(YbpZ en ev msg Me(proj1(proj1 Credit))Cells Link Ext(proj1(proj1 Geo))Keep)as Protected.
apply(YiPz en ev rec msg cap Me Geo Low(proj1(proj1 Credit))Link Ext).
intros site f args Help Here;apply orb_true_iff in Help as[Help|Help];apply bool_decide_spec in Help;subst f.
- exact(Delegate site args Here).
- intros s b ls rt r z At Live Enter Run Flow.
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
set(st:=set_locals ls(dec_clock s))in*.
assert(Inside:reached Ya4 en YaN st).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(YbpX en s ev msg site args C Link Protected At Here)as L.
refine(YiPv start st ev rec msg cap M(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root Inside)Geo Low(proj1(proj1 Live))L Ext(YiPx input ctxt s0 k en st ev rec cap D Arena Root Inside(proj1(proj2(proj1 Credit)))Geo Low(Tables st r z Inside Run Flow))_ st r z(reached_root _ _) (YAY s st ev rec cap eq_refl Live)Run _).
+intros q xs I Call;exact(YiPo start en st ev rec cap M Root Inside Geo q xs Call).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YjQH input ctxt s0 k lower cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->YjQF start lower cap.
Proof.
intros D start U P Setters Au prep en fin ev rec msg gas rv Limit SiteP CutP Exit Sub SameP Root Cut Geo Low Link Ext Credit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YiPq start en lower M(Qaw.Yaa _ _ _ D)U P Root Cut)as Arena.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Tables:forall st r z,reached Ya4 en YaN st ->evaluate(YaN,st)=(r,z) ->Yah r ->YiPy st ev rec).
{ intros st r z At Body Good a I.
pose proof(YiPR _ _ _ _ _ _ _ _ Run At Body)as T.
pose proof(YiPS _ _ _ _ _ _ Sub Run)as T1.
exact(timed_setter_frames start st z r(lower+1)a Setters(reached_trans _ _ _ _ _ _ Root At)Body Good ltac:(lia)). }
destruct(Yl en msg 8)as[te]eqn:Named.
destruct(decide(Yl en te 152=panSem.Word(n2w 0)))as[Empty|Present].
2:{ pose proof(YiQK input ctxt s0 k lower en ev rec msg gas D U P(Au prep en SiteP CutP Sub SameP Exit)Root Cut Geo Low Link Ext Credit)as Action.
exact(YjQG input ctxt s0 k en ev rec msg gas D Arena Root Geo Low Link Ext Credit Action Tables en _ fin(reached_root _ _)Credit Run Logic.I). }
destruct(YSN false en fin ev msg te rv(proj1 Me) (proj1(proj1 Credit)) (Ycr en ev 112 Me(proj1 Geo)ltac:(lia)eq_refl)Link Named Empty Run)as(st&z&v&At&Same&Dispatch&End).
apply(YAY z fin ev rec _(f_equal(@Yx _)End)).
pose proof(YAY en st ev rec _(f_equal(@Yx _)Same)Credit)as Live.
assert(L:Yl st ev 112=panSem.Word msg)by(change(Yl(Yj st)ev 112=panSem.Word msg);now rewrite Same).
refine(YiPv start st ev rec msg gas M(Qaw.Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Geo Low(proj1(proj1 Live))L Ext(YiPx input ctxt s0 k en st ev rec gas D Arena Root At(proj1(proj2(proj1 Credit)))Geo Low(Tables st _ z At Dispatch Logic.I))_ st _ z(reached_root _ _)Live Dispatch Logic.I).
intros site xs I Here;exact(YiPo start en st ev rec gas M Root At Geo site xs Here).
Qed.
Theorem YjQI input ctxt s0 k lower post cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjQF start lower cap ->YiQ9 cap start post ->exists child rec gas,Ykn child rec[] /\gas<=cap/\QvI.root_credit post child rec gas.
Proof.
intros D start U P Cut Cap Cases(u&child&rec&gas&work&Ready&Prep&Work&Geo&Gas&Meter&_).
exists child,rec,gas;split;[exact Geo|split;[exact Gas|]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
assert(Fund:QvI.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YDx u post work(YN _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(YAY u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcDl QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd82 input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd80 input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Yxt _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(YAY fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(YAY u en _ _ _ Same Fund)Done)).
Qed.
End QcyM.
Module QcyN.
Import QcTP QcT5 QcyM.
Import Qg2 QtU Qpy QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak Qaj.
Import asm.
Import QU QiB QaM QaX Qa2 Qa7 Qaj Qbe QQ QbX Qai.
Import Qa5 QIT.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN QQ Qah Qaw Qa3.
Import Qai QY QJ QaH QbP Qd9 QeG Qa2.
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
Import QQ Qaj Qab QbP QvI QaH Qck QaA QG.
Import SourceSemantics.
Import Qah Qak QbX.
Import list.
Import Parameters.
Import QG QbP QfF Qap QaH.
Import QiB Qdx QY QNl QAR QcTJ Qac QvI Qa2 Qzr Qd8 QfP Qai QcTL Qaw Qa5 QU QcoH Qd9 QIT QcoI QkR Qkd QcoK QeW QcoQ QzA QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QAj Quf QcyL.
Local Opaque evaluate Yi guestAst.
Theorem YjQJ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->Yit start lower ->Yj1W start lower YFk.
Proof.
intros D start U P Pack Setters Auth Sites h Time Site First.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YNg start lower M(Yaa _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcT u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YQi start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower 30000000 D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(YcN7 start h(proj1 M)Site)as(x&y&Earlier&Later&At&Call&End).
destruct(YiQM start x(proj1 M)At)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:forall prepared_state,lower<=clock prepared_state ->reached QG.entry_call start prepared prepared_state ->YiQ9 30000000 start prepared_state).
{ intros prepared_state Cut prepared_site.
destruct(Yj1f input ctxt s0 k prepared_state lower D U P Warm Deploy Child Cut prepared_site)as(u&ev&rec&gas&work&Re&Prep&Grade&Geo&Cap&Rest).
exists u,ev,rec,gas,work;refine(conj Re(conj Prep(conj Grade(conj Geo(conj _ Rest)))));lia. }
destruct(YjQI input ctxt s0 k lower post 30000000 D U P ltac:(lia)ltac:(lia)Depth(Meter post ltac:(lia)Rp))as(ev&rec&gas&Geo&Cap&Fund).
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
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch Cap Busy Exit Run ltac:(lia)Other). }
destruct(Yj1D h ev rec gas(YAY last h _ _ _ End Final))as(n&Pot&Max).
exists n;split;[exact Pot|change(n<=30000002);lia].
Qed.
End QcyN.
Module QJt.
Import QhQ QcT5 QsG QcTS QcyK.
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
Import QT Qag QdX Qj5 Qcu Qil Qaa QiK QaG QbD Qah QnN Qg4 QmD Qn2 QbP QaV QQ QbF QaH Qac Qai Qay QmV QjF QdI Qna Qd8 QeW QkR QJ Qab Qgz Qck QY QN QG Qao QdU Qng Qk1 Qak QaA.
Import HostMemory.
Import BBCopy Qah QQ Qai QN QG Qga.
Import Parameters SourceSemantics.
Import QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QbD Qcj QY Qiq QaG Qkh QdX Qaa Qab Qac QfW Qfp Ql5 QfY Qa2 Qbp Qb7 Qao Qay QaP Qgm Qjv Qah QQ Qai QgZ Qeb QeD Qga.
Import Qd9 Qmw BBPc BBJump BBSwap BBCopy Qee QbL Qfy Qj5 Qg9 Qri Qrj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAj Quf QcyL.
Local Opaque evaluate Yi guestAst.
Theorem YjQK input ctxt s0 k lower head ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQS start lower ->Y3d start(lower+1) ->Yit start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YF head ev ->YiPf head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcN7 _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YF x ev).
{ unfold YF in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YjQD input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(Y0a input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(YiPg y head ev End).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yerq _ _ _ _ _ Call)).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(YiPf last ev).
destruct(classic(YkC x ev))as[Q|B].
- exact(YiPi en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(YiPh en last ev);[|exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Yfq ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold Yn8 in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold Yn8 in I;rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiQi input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiC _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur(QY.reached_trans _ _ _ _ _ _ Xt(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y4x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YjQL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->Yj1W start(lower+1)YFk ->YiPa start(lower+1) ->Yfzq start(lower+1+1) ->YiCK start(lower+1).
Proof.
intros D start U P Setters Au Sites Heads Debits Steps head x y j At Past On Run Next Cut.
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(proj1(Ym0 start lower(lower+1)ltac:(lia)Au))as Au1.
pose proof(YiQX input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(YiQW input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields)as OpAuth.
pose proof(YiQW input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Yas _ _ _ _(Yck head x Past))as Tx.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Fund:exists n,YBo 1 head=Some n/\n<=30000002).
{ exact(Yj1g input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:YlF(Qb7.Ydf head)).
{ apply(YgBk head Fund);intros ev Ev;apply YdH4.
exact(YjQK input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev). }
assert(Blocks:YiPb start(lower+1)).
{ intros h z Ah Pz _ _.
exact(YiPe input ctxt s0 k z D(reached_trans _ _ _ _ _ _ Ah(Yck h z Pz))). }
assert(Meter:Yrj head(lower+1)).
{ refine(YiPd input ctxt s0 k(lower+1)(lower+1)D U P(N.le_refl _)Debits Blocks head At Root _).
intros z Pz Oz Tz.
refine(proj1(Yfzl start head(lower+1+1)_ _ z Pz Oz ltac:(lia))).
- destruct Fund as(n&Pot&_);pose proof(YdYU head n Pot)as Rs.
apply Yfzo,(Yfzp start(Qb7.Ydf head)Rs(Ydzd input ctxt s0 k lower head D U P At ltac:(lia)Rs(YiQj input ctxt s0 k lower D U P(YiQU input ctxt s0 k lower D U P Setters OpAuth) (YiC _ _ Setters)Au1 Sites head At ltac:(lia)))).
intros ev Ev;exact(YiQk input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev:Yad head ev).
- intros a b Pa Oa Ra Ob Cb(Ba&_).
destruct(Yaz YA YR(dec_clock a))as(i&W).
exact(Yfzo start b(Steps head a b i At Pa Oa Ra Ob Cb Ba W)). }
pose proof(proj1(Ysc x(dec_clock x)(Meter x Past On ltac:(lia))eq_refl))as Ready.
intros;contradiction.
Qed.
End QJt.
Module QcyO.
Import Quf QhQ QsG QcTS.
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
Import QT Qj5 Qil QiK QnN QmD Qn2 QbF QaH Qai QmV QjF Qna QeW QJ Qab QG Qng.
Import HostMemory.
Import BBCopy Qai QG.
Import Parameters SourceSemantics.
Import QT.
Import Qas QG QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 Qbp Qb7 QaP Qjv Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qj5.
Import QJt Qeb Qee QAj Qd9 Qgm.
Open Scope N_scope.
Lemma YjQM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->Yj1W start(lower+1)YFk ->forall head,reached QG.entry_call start driver head ->lower+1<clock head ->YlF(Qb7.Ydf head).
Proof.
intros D start U P Setters Au Sites Heads head At Cut.
pose proof(Ym0 start lower(lower+1)ltac:(lia)Au)as Au1.
pose proof(YiQX input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(YiQW input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
assert(Fund:exists n,YBo 1 head=Some n/\n<=30000002).
{ exact(Yj1g input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:YlF(Qb7.Ydf head)).
{ apply(YgBk head Fund);intros ev Ev;apply YdH4.
exact(YjQK input ctxt s0 k lower head ev D U P Setters BufAuth(proj1 Au1)Sites At ltac:(lia)Ev). }
exact Root.
Qed.
End QcyO.
Module QcyP.
Import QhQ QsG QcTS QcTY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qmw QcE Qj5 FrameIterationWork Qa3 QbD Qbp QaP QaH Qb7 Qai Qay QeW QJ QiV QbL QN QG Qao.
Import QgQ.
Import Qm4.
Import panLang.
Import QkN Qf3 QbZ Qaw Qgp Qj5 QdM QaF Qcm FrameIterationWork Qa3 QbS QaG Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qhb Qai Qcc Qay Qb4 QeW QlP QJ Qab Qaj QgQ QcLS QcKu QY QN QG Qao Qa2.
Import QcE QbD QfY.
Import BBCopy.
Import QcLT.
Import QlE BBPc.
Import QaR Qb0 Qan QCW Qk4 Qm4 QIa QcKe Q5b QoK.
Import Quf.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjQN input ctxt s0 k lower head bs tx msg fence first Live(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->Yit start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head -> (Qb0.Yoy(Ydf head) ->I(Ydf head)) ->Yi1I start head(lower+1+1)bs tx msg fence first Live I ->Yi1H start head(lower+1+1)bs tx msg fence first(fun x=>Live x/\I x) ->forall x,live_history Live head x ->Yam Yap x=true ->lower+1+1<=clock x -> (Yb4 start x/\Yo4 bs tx msg fence first x) /\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Move Step.
intros x Past.
induction Past as[|a b Hist IH Past Enabled Run La Lb];intros On Time.
- change(lower+1+1<=clock head)in Time.
destruct(Ycd _ _ _ U P)as(Up&Pp).
pose proof(Y4F start(lower+1) (lower+1+1)ltac:(lia)Prologue)as Transfers.
pose proof(proj1(Ym0 start(lower+1) (lower+1+1)ltac:(lia)Auth))as Rows.
pose proof(YGG input ctxt s0 k(lower+1+1)D(YiC _ _ Ready)Rows Transfers Up Pp head ltac:(lia)At)as Root.
split;[|exact(Seed Root)];split;[|apply Yi15;exact Root].
pose proof(YiQX input ctxt s0 k(lower+1)D Up Pp(proj2 Auth))as Fields.
pose proof(YiQj input ctxt s0 k(lower+1)D Up Pp(YiQU input ctxt s0 k(lower+1)D Up Pp Ready(YiQW input ctxt s0 k(lower+1)_(fun ev a H=>or_introl H)D Fields)) (YiC _ _ Ready)Rows Transfers head At Time)as Place.
refine(Yfzp start(Ydf head)Root(Ydzd input ctxt s0 k(lower+1)head D Up Pp At ltac:(lia)Root Place)_).
intros ev Active;exact(YiQk input ctxt s0 k(lower+1)head ev D Up Pp Ready(YiQW input ctxt s0 k(lower+1)_(fun ev a H=>or_intror H)D Fields)Rows Transfers At Time Active:Yad head ev).
- pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock a))with(clock a-1)in Cl.
destruct(IH Enabled ltac:(lia))as((Bank&Keys) &Inv).
destruct(Yaz YA YR(dec_clock a))as(j&W).
pose proof(Move a b j Past Enabled Run On La(Lb On)Time W Bank Keys Inv)as After.
exact(conj(Step a b j Past Enabled Run On(conj La Inv) (conj(Lb On)After)Time W Bank Keys)After).
Qed.
Theorem YjQO input ctxt s0 k head cut bs tx msg fence first(owns:word 64->N->Prop) (Live Aux:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->let lower:=cut+1 in w2n YG<=w2n bs ->owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 head bs tx msg fence first owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi3f start bs tx msg fence first Live ->Yi3i head lower Live ->Yi3k start head lower bs tx msg fence first Live Aux -> (forall x,live_history(packet_live Live start bs tx msg fence first)head x ->Yam Yap x=true ->lower<=clock x ->Yb4 start x/\Aux x) ->forall y,live_history Live head y ->Yam Yap y=true ->lower<=clock y ->live_history(packet_live Live start bs tx msg fence first)head y/\ Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros D start At U P Ready Auth Prologue lower Front Region Initial Tables Read Ranges Other Banks y History.
induction History as[|x y Past IH Prefix On Run Lx Ly];intros Next Low.
- split;[constructor|].
change(lower<=clock head)in Low.
unfold lower in*.
pose proof(YiQg input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof(Prologue)as Transfers.
pose proof(proj1(Ym0 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YGG input ctxt s0 k(cut+1)D(YiC _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiQX input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiQj input ctxt s0 k cut D U P(YiQU input ctxt s0 k cut D U P Ready(YiQW input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields)) (YiC _ _ Ready)Rows Transfers head At Low)as RootPlace.
pose proof(YfEf start(Ydf head)Root(Ydzd input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
split;[|split;[exact(Yi24 head msg Root Seed)|]].
2:{ split;[|exact(Yi26 head Root Seed)]. exact(Yi2K head bs tx msg fence first owns Root Seed(Ya0 head(Ydf head)bs tx msg fence first eq_refl owns Initial)). }
refine(YfRg start(Ydf head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
assert(Time:lower<clock x)by lia.
destruct(IH On ltac:(lia))as(Hist&Full&Old&Owned&Order).
destruct(Banks x Hist On ltac:(lia))as(Buffered&Evidence).
enough(After:Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y).
{ split;[|exact After].
exact(history_next _ _ x y Hist Prefix On Run(conj Lx(conj Full(conj Old(conj Owned Order)))) (fun Now=>conj(Ly Now)After)). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Prefix))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(Other x y j Prefix On Run Next Lx Past(Ly Next)Low W Evidence Buffered Full Old Owned Order)as(Cleanup&Remaining).
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(classic(YbS(dec_clock x)y j))as[Clean|NC];[exact(proj2(Cleanup Clean))|].
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Pack ev rec tail(conj E(conj Cur Spill)))as((l&X) &_).
assert(Buf:Yad a ev).
{ destruct Buffered as(e&r&rest&rt&st&LiveE&_&_&_&_&Buf&_).
pose proof(proj1(proj1 LiveE))as EE;unfold YF in E,EE;rewrite E in EE;injection EE as<-;exact Buf. }
assert(Done:((Ylf op \/w2n op=64 \/w2n op=92) \/Ye6 a op \/Ynd a(w2n op)) ->xinv ev rec tail l u/\Yeu a u ev rec/\Yi2E u(Yi2C msg) ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y).
{ intros Kind(Xu&Obs&Su&OrdU).
split.
2:{ split;[exact(YzZ u y msg End Su)|].
split;[|exact(YEJ u y End OrdU)].
refine(YDa u y bs tx msg fence first End _).
refine(Yi3d input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns D Site Kind Front Buf Arena Fetch Mi Nest X(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))) (Ya0 x a bs tx msg fence first eq_refl owns(Tables x Lx))Region Call(YzZ x a msg eq_refl Old)(YDa x a bs tx msg fence first eq_refl Owned) (YEJ x a eq_refl Order)_).
intros Code;exact(Read x a u op Lx Code eq_refl Site Fetch Call). }
refine(Yi3g start x y ev rec tail l Full(conj E(conj Cur Spill))ltac:(lia)_(YfR u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros addr A;change(memory(Yj y)addr=memory x addr);rewrite End;exact(Obs addr A). }
destruct(classic(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)))as[Arith|OtherOp].
{ pose proof(Tables x Lx)as Rt.
refine(Done _ _);[clear - Arith;tauto|]. exact(Yi3b input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns(Yi2C msg)D Site Arith Front Buf Arena Fetch Mi Nest X(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))) (Ya0 x a bs tx msg fence first eq_refl owns Rt)Call(YzZ x a msg eq_refl Old) (conj(YzZ x a msg eq_refl Old)(YEJ x a eq_refl Order))). }
destruct(classic(Ye6 a op))as[Test|No].
2:{ pose proof(reached_child _ _ _ _ _ _(Yck head x Prefix) (while_body_run _ _ _ w Guard NZ Cl))as InDriver.
destruct(Yg5L _ head(dec_clock x)y(proj1 Mi)InDriver Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:lower<=clock u)by(rewrite EndClock in Low;exact Low).
refine(Remaining pc u op Pc Site Fetch OtherOp Call End LocalSite TimeU NC EndClock No(Yi3j a op OtherOp No _)).
exact(Ranges x Prefix On ltac:(lia)Past a op eq_refl LocalSite Fetch). }
destruct Arena as(hp&fp&sp& (H&_) &_&Max&_).
apply(Done(or_intror(or_introl Test))).
exact(Yi2J input ctxt s0 k a u root stack ev rec tail op hp l(Yi2C msg)D Site Test Fetch Mi Nest X H Max(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill)))Call(conj(YzZ x a msg eq_refl Old)(YEJ x a eq_refl Order))).
Qed.
Theorem YjQP input ctxt s0 k lower head bs tx msg fence first(owns:word 64->N->Prop)Live(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->Yit start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head -> (Qb0.Yoy(Ydf head) ->I(Ydf head)) ->w2n YG<=w2n bs ->owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 head bs tx msg fence first owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi3f start bs tx msg fence first Live ->Yi3i head(lower+1+1)Live ->Yi3k start head(lower+1+1)bs tx msg fence first Live(fun x=>Yo4 bs tx msg fence first x/\I x) ->let Strong:=packet_live Live start bs tx msg fence first in Yi1I start head(lower+1+1)bs tx msg fence first(fun x=>Strong x/\live_history Strong head x)I ->Yi1H start head(lower+1+1)bs tx msg fence first(fun x=>(Live x/\live_history Live head x) /\I x) ->forall x,live_history Live head x ->Yam Yap x=true ->lower+1+1<=clock x -> (Yb4 start x/\Yo4 bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Front Region Initial Tables Read Ranges Steps Strong Move Step.
assert(Banks:forall x,live_history Strong head x ->Yam Yap x=true ->lower+1+1<=clock x ->(Yb4 start x/\Yo4 bs tx msg fence first x) /\I x).
{ intros x H On Time.
refine(YjQN input ctxt s0 k lower head bs tx msg fence first(fun x=>Strong x/\live_history Strong head x)I D Ready Auth Prologue U P At Seed Move _ x(YiNM Strong head x H)On Time).
intros a b j Past E Run N(((La&_) &Ha) &Ia) (((Lb&_) &Hb) &Ib).
exact(Step a b j Past E Run N(conj(conj La(Yi3h Live start bs tx msg fence first head a Ha))Ia) (conj(conj Lb(Yi3h Live start bs tx msg fence first head b Hb))Ib)). }
intros x H On Time.
destruct(Ycd _ _ _ U P)as(Up&Sp).
destruct(YjQO input ctxt s0 k head(lower+1)bs tx msg fence first owns Live(fun x=>Yo4 bs tx msg fence first x/\I x)D At Up Sp Ready Auth(Y4F start(lower+1) (lower+1+1)ltac:(lia)Prologue)Front Region Initial Tables Read Ranges Steps(fun a K E L=>let R:=Banks a K E L in conj(proj1(proj1 R))(conj(proj2(proj1 R))(proj2 R)))x H On Time)as(Prefix&Packet).
exact(conj(proj1(Banks x Prefix On Time))(conj Packet(proj2(Banks x Prefix On Time)))).
Qed.
End QcyP.
Module QcyQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QcE Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qay QJ QiV QN Qao.
Import QgQ QcKe Q5b.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QcQ2 Qi4 QoK QZ Qo1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Steps.
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Let Strong:=packet_live Live start bs tx msg fence first.
Hypothesis Move:YiHb start head cut bs tx msg fence first(payment_history Strong head).
Lemma YjQQ:Yi1I start head cut bs tx msg fence first(payment_history Strong head) (Yp2 head bs msg).
Proof.
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
exact(proj1(Move x y j Past On Run Next Lx Ly Time W Bank Keys Targets)).
Qed.
  Theorem YjQR: (forall x,live_history Live head x ->Yam Yap x=true ->cut<=clock x -> (Yb4 start x/\Yo4 bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\Yp2 head bs msg x) ->forall x,live_history Live head x ->Yam Yap x=true ->cut<=clock x ->Yl x msg 32=Yl head msg 32.
Proof.
intros Prefix x Hist On Time.
enough(Both:live_history Strong head x/\Yl x msg 32=Yl head msg 32)by exact(proj2 Both).
revert On Time;induction Hist as[|a b H IH Past Enabled Run La Lb];intros On Time.
- split;[constructor|reflexivity].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(T:cut<=clock a)by lia.
destruct(IH Enabled T)as(Ha&Cell).
destruct(Prefix a H Enabled T)as((Bank&Keys) &Packet&Targets).
pose proof(history_next _ _ a b H Past Enabled Run La Lb)as Next.
assert(A:Strong a)by exact(conj La Packet).
assert(B:Strong b)by exact(conj(Lb On)(proj1(proj2(Prefix b Next On Time)))).
pose proof(history_next _ _ a b Ha Past Enabled Run A(fun _=>B))as Hb.
destruct(Yaz YA YR(dec_clock a))as(j&W).
split;[exact Hb|].
exact(eq_trans(proj2(Move a b j Past Enabled Run On(conj A Ha)(conj B Hb)Time W Bank Keys Targets))Cell).
Qed.
End Steps.
End QcyQ.
Module QcyR.
Import QhQ.
Import Quf Qia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas FrameIterationWork Qa3 QaP QaH QeW QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN Qa2.
Import QpX QdL Qo7 Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjQS(start:state 64 HostMemory.HostMemory)lower:=setter_tables_from start lower/\Yih start lower/\ Yit start lower/\ YiNO start lower/\ Yqx start(lower+1) /\ Y1F start(lower+1) /\ Yf7 start(lower+1) /\ YwX start lower.
Import Quf Qia QcyQ QcQ2 Qa3 Qn6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QeW QhK QN Qd2 QdL Qas Qbp Qab QaP Qa3 QcJ Qo7.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
End QcyR.
Module QcyS.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb.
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
Import QT Qah QQ QaH Qgk QAi Qac Qai QJ QaU Qab QQt QcG QkY QfF QY QN QG Qby Quf QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Q4B QcwF QcwG Qi4 QcQ0 QfI QLN QnJ QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb7 Qa2 Qlp.
Import Qat QYX.
Import Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD QaX Qa5 QaU QU6 QZg QmH Qe9 Qhv QkV Qbw QaI QRe.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjQT(start p head:S)lower msg:=exists child bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,QT8.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child/\ (exists sc,reached QG.entry_call start YcT sc/\lower+1+1<=clock sc/\reached YcT sc YaA p) /\ (Yj6k start head/\YbF head msg/\ YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)) /\ YAP head dir(w2n tx) /\YMW head dir.
Theorem YjQU input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QZg.YapQ start x p msg ->YjQT start p head lower msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(ToP:reached YcT sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP))).
assert(Shape:exists key sh q,YcT=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj28 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(Yas _ _ _ _ ToP)as Tsc.
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YR0 input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjNN input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS& (Order&ChildLinks) &_&Ts&Dir&Later).
rewrite<-Ep in OpenS,Order,ChildLinks,Dir,Later.
destruct(Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
pose proof(eq_trans(eq_sym Ts)Ts1)as E1;injection E1 as<-.
assert(dir1=dir).
{ destruct Later as(_&_&_&Names);pose proof(Names(strlit "bal_accounts")ltac:(cbn;tauto))as Nd.
pose proof(eq_trans(eq_sym(eq_trans Nd DirS))Dir)as E;now injection E. }
subst dir1.
destruct(YjNX input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child D U P Seeds Rp OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut(Area p Later))as(Limit&Layout).
exists child,bo,arr,pl,rows,n,bs,ws,key,tx,log,buf,dir,floor,fence,first,packet,stop.
split;[exact OpenS|split;[|split;[|exact(conj Limit Layout)]]].
- exists sc;split;[exact Rc|split;[lia|exact ToP]].
- exact(YjNQ input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child D U P Seeds Setters Auth Transfers At Rp OpenS Order ChildLinks Prep PX Store Same Snap Txs0 StartRun Head Cut CutH Limit Layout).
Qed.
End QcyS.
Module QcyT.
  Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QeW QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs.
Import QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QaH QT Qap QN Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QeW QN.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna QeW Qng QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QaM QeW QJ QN QmN QS7 Qh5 QhK QcJ Qn8 Qab Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeW Qn6 QqK QpX.
Import Qbu.
Import Qrs QcSW.
Import Qceo Qcep Qne Qq1 QqG Qoz Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qas Qj5 Qa3 QaP QaH Q1a Qlj QgQ Qh4 QcJ QcG QfF QN Qa2 Q0O QnZ.
Import FrameIterationWork.
Import Qcd4 Qcd1 Qcd2 Qcd3 Qat Qcd6 Qcfl.
Import QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QcZT QfI QcU5 QpB Qcs QJ.
Import BBCopy.
Import Qab QoF Qn8 QgZ Qbp QT Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import QcJ.
End QcyT.
Module QcyU.
  Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QeW QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs.
Import QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qah Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG Qd5 Qb8 QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QY QeG Qcs Qjc QcG Qby Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QhI QbY Qb8 Qd5 QdK Qe8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy Qac Qah.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv Qai QeW QY QN QG.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna QeW Qng QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qb8 Qgr QdK Qe8 QaM QQ Qai QeW QJ QN QG QmN QS7 Qh5 QhK QcJ QUh Qac QY Qah Qn8 Qab Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeW Qn6 QqK QpX.
Import Qbu.
Import Qrs QcSW.
Import Qceo Qcep Qne Qq1 QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qas Qj5 Qa3 QaP QQ QaH Qai Q1a Qlj QgQ Qh4 QcJ QcG QfF QN QG Qa2 Q0O QnZ.
Import FrameIterationWork.
Import Qcd4 Qcd1 Qcd2 Qcd3 Qat Qcd6 Qcfl.
Import QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QcZT QfI QcU5 QpB Qcs QJ.
Import BBCopy.
Import QY Qab QoF Qn8 Qah QgZ Qbp Qac QT Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Q5m.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import Qhv QcJ QZg Q5m QMn QSa QNp QkP Qcpl.
    Lemma YjQV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower+1<=clock sys ->reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Y09 Yk2 b Yof first sys ->Yj6o start sys.
Proof.
intros D start U P Systems Txs.
intros sys b first Rs Time B First(rv&mid&t&Run&Eq&Cl&Tail&Path).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M B)as Mb.
pose proof(path_mapped _ _ _ _ Mb Tail)as Mt.
destruct(Ycu8 t sys Mt Path)as(h&ToH&Hs&_).
assert(BH:reached YaM b Yja h).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail ToH). }
pose proof(reached_trans _ _ _ _ _ _ B BH)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct history_call_is_system as(args&Args).
assert(Hs':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)Yhd)h(Yh guestFn_process_unchecked_system_transaction)sys)by(rewrite<-Args;exact Hs).
destruct(Yfza args Yhd h sys Mh Hs')as(en&Ren&Fen&Entry&Cases).
destruct Cases as[->|Later].
2:{ assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
assert(RenRoot:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)en).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change Yja with(Seq Ygk Yhd);rewrite Args;exact Ren. }
exact(YjAW input ctxt s0 k b h args en sys(lower+1)D U P Systems Txs B Rh Origin Entry RenRoot Rs Time Later). }
assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
exact(Yj6r input ctxt s0 k b h args sys(lower+1)D U P B Origin Entry Rs Time).
Qed.
End QcyU.
Module QcyV.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 QSb QAD.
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
Import QZ QT Qa4 QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbP.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qcvg Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import Qaf Qj9 Qf5 QXv QdF QcwC Qcxj Qcxl Qcxp Qcxq QAD.
  Section Words.
Context {Yjm:MessageWords}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem created_launched_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ fee_rows msg tx log fence head.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
pose proof(evaluate_clock _ _ _ _ StartRun)as Tx.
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
destruct(Yj28 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x en In LiveX)as Initial.
pose proof(FrameRows x en In LiveX FeeX)as FeeEn.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head(eq_trans Head Back)Lm)|].
exact(FrameRows mid head(eq_trans Head Back)Lm Fm). }
pose proof(reached_trans _ _ _ _ _ _ RX AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
assert(Time:cut<=clock mid).
{ pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A;lia. }
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(EvEn:YF en child)by(unfold YF;now rewrite Gen).
assert(Name:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gen.
pose proof(Ye8 input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)(eq_trans SameU In))Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF(eq_trans SameU In)SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX(reached_trans _ _ _ _ _ _ AtStart Site))as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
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
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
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
Theorem YjQW input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YeV tx log head/\YqH head tx fence/\ forall i,List.In i message_offsets ->Yl head msg i=Yl p msg i.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut.
set(W:=(fun i v=>v=Yl p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct(@created_launched_journal W input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child D U P Seeds Rp Orders Open K Prep PX Store Same Snap Txs StartRun Head Cut)as(Live&Fee&St&Words).
split;[exact Live|split;[exact Fee|split;[exact St|]]].
unfold words_kept,kept_words,W in Words;exact Words.
Qed.
End QcyV.
Module QcyW.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL Qaa QcK QXH Qcu Qag QGS QJ QVV QJm Qx9 QSb.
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
Import QZ QT QU QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qby Quf Qcm8 QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qam QaK.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg Qcm6 QcwD QcHV Qib.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qb2 QboR.
  Import QcwF Qcxj Qcxl Qcxp Qcxq QcyV.
  Theorem YjQX input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->Yit start(lower+1) ->reached QG.entry_call start YaA p ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->Ybi p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->YF head child/\Yl head child 16=Word(n2w 0) /\Yl head child 112=Word msg/\Ybi head child msg.
Proof.
intros D start U P Seeds Setters Auth Busy Rp Orders Open Links Prep PX Store Same Snap Txs StartRun Head Cut.
destruct(YjQW input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut)as(_&_&_&Words).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjNp input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep ltac:(lia))as((LiveS&_&_&_&Active) &_).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k(lower+1)p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&_&_&rec&Cur&Fr&Low&Gap).
destruct Open as(_&_& (Layout&Link&_) &_).
assert(Site:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(YrU p)).
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(Prepared:forall i,List.In i[16;112;168;176] ->Yl s child i=Yl p child i).
{ apply(Yivx input ctxt s0 k(lower+1)p s child D Up Pp Setters Auth Site Layout Prep);lia. }
pose proof(YhpE input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(Snapped:forall i,List.In i[16;112;168;176] ->Yl x child i=Yl s child i).
{ destruct Snap as(snap&Snap);intros i I.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w)).
{ apply YdQ;rewrite(f_equal snd Same:globals z=globals s),<-Gl;exact Cur. }
destruct(YbT _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
unfold Yl;rewrite<-(f_equal fst Same:memory z=memory s);apply Keep.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
pose proof(Yivu input ctxt s0 k lower x y child D U P Setters Auth Busy RX ActiveX Cut StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yl head child i=Yl p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yl;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yao _ _(proj1 active_writer_table)(start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Zero|].
split;[rewrite All by(cbn;auto);exact Link|].
destruct Links as(A&B);unfold Ybi in*.
change(theWord(Yl p child 168)=theWord(Yl p msg 152))in A;change(theWord(Yl p child 176)=theWord(Yl p msg 160))in B.
change(theWord(Yl head child 168)=theWord(Yl head msg 152) /\theWord(Yl head child 176)=theWord(Yl head msg 160)).
rewrite !All,!Words by(unfold message_offsets;cbn;auto);exact(conj A B).
Qed.
End QcyW.
Module QcyX.
    Import QYy QZy QhA Qek.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QcK QXH Qag QGS QJ QVV Qw2 QJm Qx9 QSb Qdv.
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
Import QZ QT QU Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qby Quf QhQ QcU6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD Qib.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qb2.
Import Q4B QcwF QcwG Qi4 Qim QcQ0 Qjx QfI QcU1 QLN QnJ QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb0 Qb7 Qa2 QkD Qlp QeA Qan.
Import Qe9 QmH QZF QeB Qat QYX.
  Import Qcwr Qcxj Qcxl Qcxq QcyV QcyW.
  Lemma YjQY {F}(s:state 64 F)bs msg key(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) ->Yl s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key ->w2n msg+40<=scratchStart ->Ycg 20 owns key ->Yjv s msg owns/\ (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) /\ Yny owns s.
Proof.
intros Ptr Name Place Fit Query.
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YmQ _ e r _ Ch _(spill_root(Ydf s)e r Tag))as Eq.
injection Eq as ->.
apply YiHR;split.
+left;exists msg,key;exact(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_intror(conj Name Place))))).
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Theorem YjQZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start YaA p ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop base ->YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p child ->YbF p msg ->Ybi p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->YAP head dir(w2n tx) ->YMW head dir ->Yj6k start head/\YbF head msg/\ YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head).
Proof.
intros D start U P Seeds Setters Auth Transfers At Rp Orders Open Order Links Prep PX Store Same Snap Txs StartRun Head Cut Time ReadLimit CacheLayout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Ym0 start lower(lower+1)ltac:(lia)Auth)as Auth1.
destruct(YjQW input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p s z x y head child D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut)as(Live&Fee&St&Words).
destruct(YjQX input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p s z x y head child D U P Seeds(YiC _ _ Setters)Auth1 Transfers Rp Orders Open Links Prep PX Store Same Snap Txs StartRun Head Cut)as(Active&Height&Link112&HeadLinks).
destruct Open as(_&Names&_&_& (_&_&_& (dst&NameP&QueryP)) & (_&_&_&Place) &_).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Limit).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
destruct Live as(Reg0&Cold&Cache).
assert(Warm:YbF head msg).
{ change(w2n msg+176<=w2n(theWord(Yl head msg 152)) /\w2n(theWord(Yl head msg 152))+88<=w2n(theWord(Yl head msg 160))).
rewrite !Words by(unfold message_offsets;cbn;auto);exact Order. }
destruct(YiO8 head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ base Reg0 ReadLimit Warm FloorBound)as(hp0&parts&records&zones&index&Hptr&Max&Frozen&G&ReadSpan).
set(read:=fun b len=>YeW head hp0 dir parts records zones b len \/YV index b len)in*.
set(owns:=fun b len=>base b len \/read b len)in*.
assert(Reg:YbK head bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet))by exact(conj G(proj2 Reg0)).
assert(CoverR:YfH dir(w2n arr+128) (w2n tx)owns head).
{ exists hp0,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(ReadSpan b len Q)). }
assert(Reads:exists sel:word 64->N->Prop,YfH dir(w2n arr+128) (w2n tx)sel head/\Yga sel head/\ (forall p len,sel p len ->owns p len) /\(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)).
{ exists(YibQ head(w2n tx)owns).
split;[exact(YibS head dir(w2n arr+128)(w2n tx)owns CoverR CacheLayout)|].
split;[exact(YibR head(w2n tx)owns)|].
split;[intros q len Q;exact(proj1 Q)|].
intros q len Q;pose proof G as(h2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B q len(proj1 Q))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 Q)))). }
pose proof(YjNP input ctxt s0 k lower x y head child D U P Setters Auth Transfers At Time(reached_trans _ _ _ _ _ _ Rp PX)StartRun Head Cut Active)as Placed.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;apply Protect;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len I0;left;exact(Protect b len I0)).
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply Sub;apply Ylb).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp PX))as Mx.
assert(NamesHead:YbC head log).
{ destruct(Names _ _ PX)as(Jx&Cx);destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
- rewrite(Yao _ _ CJ(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Jx.
- rewrite(Yao _ _ CC(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Cx. }
assert(Only:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as E0;exact(eq_sym E0). }
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(NameH:Yl head msg 32=Word dst)by(rewrite Words by(unfold message_offsets;cbn;auto);exact NameP).
assert(QueryH:Ycg 20 owns dst).
{ destruct QueryP as(Sz&Q);split;[exact Sz|intros a I0;destruct(Q a I0)as(b&len&B0&C0);exists b,len;exact(conj(or_introl B0)C0)]. }
destruct(YjQY head bs msg dst owns ltac:(intros ev Act;rewrite(Only ev Act);exact Link112)NameH(Place dst NameP)ltac:(change(w2n Yy)with scratchStart in Limit;lia)QueryH)as(Query&Initial&Target).
destruct(YjNE head bs pl rows n bo arr tx log buf msg fence first owns(proj1 Reg)Sub Src BsKey ltac:(lia)NamesHead St(proj2 Fee)Cold)as(world&kb&X&Bundle).
assert(Protected:YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)).
{ refine(YiSg input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D At U P Setters Auth Transfers Time _).
intros Root Fields;exact(YiSQ head bs pl rows n bo arr tx log buf msg fence first world kb X ltac:(lia)ltac:(lia)Root Fields Bundle). }
split;[|exact(conj Warm Protected)].
pose proof(path_mapped _ _ _ _ M At)as Mh.
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,owns;cbv zeta.
split;[exact Digit|split;[exact SpPl|split;[lia|split;[lia|split;[lia|split;[exact Sub|split;[exact KeyArr|split;[exact Geo|]]]]]]]].
split.
{ intros q Visit;exact(Yl8 driver head _ q log(proj1 Mh)ltac:(split;vm_compute;reflexivity)Visit NamesHead). }
split;[exact(proj1 Reg)|split;[exact Query|split;[exact Initial|]]].
split;[intros ev Act;rewrite(Only ev Act);exact HeadLinks|].
split;[intros ev Act;rewrite(Only ev Act);unfold Ybw;rewrite Height;reflexivity|].
split;[exact Mh|split;[apply Cover;right;split;reflexivity|split;[exact Room|split;[exact Target|split;[exact Protected|]]]]].
split;[exact Nib|split;[exact(Yj6j start head(proj1 M)At)|split;[exact Cover|split]]].
- exact(conj(conj Reg(proj1 Fee))Placed).
- exact Reads.
Qed.
End QcyX.
Module QcyY.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 QSb Qdv QAD.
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
Import QZ QT Qa4 QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbP.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK.
Import Qaf Qj9 Qf5 QXv QdF QcxI QcxJ.
  Import QcxN Qcxj Qcxl Qcxp Qcxq QcyV QAD QcmH QcmI.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem created_launched_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->QAD.wrapper_packet_origin start cut YaA p msg packet ->(forall q z,reached YaA p q z ->YbC z log) ->created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child s ->reads_kept log owns tx s ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ fee_rows msg owns tx log fence head.
Proof.
intros D start U P Seeds Rp Orders Origin Names StateS KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
pose proof(evaluate_clock _ _ _ _ StartRun)as Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct StateS as(LiveS&Fields&FeeN&_&Active).
assert(FeeS:fee_rows msg owns tx log fence s)by exact(conj(proj1 FeeN)(conj(proj2 FeeN)KeptP)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J Wk Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Wk Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YhJ s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|now rewrite Gl|exact FeeS]).
destruct(Yj28 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x en In LiveX)as Initial.
pose proof(FrameRows x en In LiveX FeeX)as FeeEn.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head(eq_trans Head Back)Lm)|].
exact(FrameRows mid head(eq_trans Head Back)Lm Fm). }
pose proof(reached_trans _ _ _ _ _ _ RX AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
assert(Time:cut<=clock mid).
{ pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A;lia. }
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(EvEn:YF en child)by(unfold YF;now rewrite Gen).
assert(Name:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gen.
pose proof(Ye8 input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))ltac:(apply Keys;cbn;tauto)Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)(eq_trans SameU In))Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF(eq_trans SameU In)SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX(reached_trans _ _ _ _ _ _ AtStart Site))as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as WorldX.
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count WorldX))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(WorldY:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log)(set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact WorldX. }
rewrite(with_count_same rn y0 End WorldY)in Fy;exact Fy.
Qed.
End Reads.
End QcyY.
Module QcyZ.
  Import QYy QZy QhA Qek.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QfF QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import QcxO Qcxk QcxL Qcxj Qcxl Qcxp Qcxq QcyY Qcwo QcmH Qib Qe9 QmH Qad QeB Qat Qau QlO QaS.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjQa input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->YEo p dir arr tx owns ->YAP head dir(w2n tx) /\YMW head dir.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut ReadsP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
pose proof Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Rest).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
destruct(YjNp input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep ltac:(lia))as(StateS&BackS&_&Band).
pose proof Open as(Origin&NamesP&_& ((TablesP&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Prep)as(DomS&_&ByteS&_).
pose proof(YI _ _ _ _ Prep Mp)as Ms.
pose proof StateS as(LiveS&FieldsS&FeeS&BagS&ActiveS).
pose proof LiveS as((Tables&Packet) &Cache&Exit).
  assert(ReadsS:YEo s dir arr tx owns).
{ destruct ReadsP as(parts&records&zones&ix&Frozen&Pieces).
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 DirF)as Pf.
pose proof TablesP as(hc&_&_&_&Phc&_&HcHi&_).
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
destruct(YjNT preparation p s(w2n hf)ltac:(cbn;tauto) (proj1 Mp)ltac:(exists hf;exact(conj Pf(conj(N.le_refl _)HfHi)))Prep)as(top&Ptop&Grow&_).
assert(Keep0:forall b len,YeW p hf dir parts records zones b len \/YV ix b len ->forall a,YD b len a ->memory s a=memory p a).
{ intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
apply Band;split;[destruct C;lia|split;[destruct C;lia|exists b,len;exact(conj Ow C)]]. }
exists parts,records,zones,ix;split.
- exact(YPL p s dir _ _ _ _ _ hf top Frozen Mp Pf Ptop Grow DomS ByteS(YjNL preparation p s(strlit "bal_accounts")None ltac:(left;reflexivity)ltac:(cbn;tauto) (proj1 Mp)Prep) (YjNL preparation p s(Yag false)None ltac:(right;left;reflexivity)ltac:(cbn;tauto) (proj1 Mp)Prep)Keep0).
- intros b len(h0&Ph0&Pc).
assert(Pe:frozen_piece p dir parts records zones ix b len).
{ exists hf;split;[exact Pf|destruct Pc as[J1|I];[left|now right]].
exact(YxF p s hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b len J1). }
destruct(Pieces b len Pe)as(Ow&Lo&Hi&Out).
split;[exact Ow|split;[exact Lo|split;[exact Hi|]]].
intros w0 q0 Lv;exact(Out w0 q0(BackS w0 q0 Lv)). }
destruct ReadsS as(parts&records&zones&ix&Frozen&Pieces).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yo item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yl in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjNV w item).
set(W:=Build_ReadPieces(fun b len=>frozen_piece s dir parts records zones ix b len \/low b len)(fun a v=>v=memory s a)w bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
set(wide:=fun b len=>owns b len \/low b len).
assert(TablesW:Y7 s bs tx msg fence first wide).
{ refine(Y3Q s bs tx msg fence first owns low Tables _).
refine(YXw s bs tx msg fence first low _ OwnC _).
intros b len Pc;right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(OrdersW:YAJ start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib(conj SpPl(conj PlBs(conj(fun b size I=>or_introl(Protect b size I))(conj Geo(conj BsKey(conj KeyLog(conj Room(conj Span Rest))))))))). }
assert(Mono:forall q,Ycg 20 owns q ->Ycg 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(StateW:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide child s).
{ destruct FieldsS as(RowsF&Link& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj(conj(conj TablesW Packet)(proj2 LiveS))(conj(conj RowsF(conj Link(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))(conj FeeS(conj BagS ActiveS)))). }
assert(BsN:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ destruct Tables as(? & ? & ? & ? &_&_&_&_&_&_&_&_&Nb&_);exact Nb. }
assert(Kept:@reads_kept W log wide tx s).
{ split;[|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]].
intros b len[Pc|Pc].
- destruct(Pieces b len Pc)as(Ow&Lo&Hi&_);split;[left;exact Ow|split;[left;lia|exact Hi]].
- destruct(LowB b len Pc)as(_&_&L1&L2);split;[right;exact Pc|split;[right;exact(conj L1 L2)|lia]]. }
pose proof(@created_launched_reads W input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child)as L.
specialize(L D U P Seeds Rp OrdersW Origin NamesP StateW Kept Prep PX Store Same Snap Txs StartRun Head Cut).
destruct L as(((TablesH&_) &_) & (_&_& (_&Values&WsH&_))).
cbn[read_piece YSb read_world W]in Values,WsH.
assert(Keep:forall b len,frozen_piece s dir parts records zones ix b len \/low b len ->forall a,YD b len a ->memory head a=memory s a)by(intros b len Pc a In;exact(Values b len a Pc In)).
pose proof(path_mapped _ _ _ _ Mp PX)as Mx.
pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Cz:code z=Yi)by(destruct(evaluate_invariants _ _ _ _ Store)as(_&_&_&_&_&_&Kc&_);rewrite<-Kc;exact(proj1 Mx)).
pose proof(f_equal(@globals _ _)Head:globals head=globals y)as Gh.
assert(Names:forall g,List.In g YjNI ->FLOOKUP(globals head)g=FLOOKUP(globals s)g).
{ intros g I;rewrite Gh.
rewrite(YjNL start_call x y g None I ltac:(cbn;tauto) (proj1 Mx)StartRun).
now rewrite(YjNL Yrm z x g None I ltac:(cbn;tauto)Cz Store),Gz. }
destruct TablesH as(top&_&_&_&Ptop&_).
assert(Grow:w2n hp<=w2n top).
{ assert(A0:YaJ(w2n hp)(globals s))by(exists hp;split;[exact Php|change(w2n hp<=w2n Yy)in HpHi;lia]).
pose proof A0 as A1;rewrite<-Gz in A1.
pose proof(YjNT Yrm z x _ ltac:(cbn;tauto)Cz A1 Store)as A2.
destruct(YjNT start_call x y _ ltac:(cbn;tauto) (proj1 Mx)A2 StartRun)as(q&Pq&Lq&_).
rewrite<-Gh in Pq;pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
pose proof(YbH _ _ _ _ PX)as Dp;rewrite<-DomS in Dp.
pose proof(reached_byte_order _ _ _ _ PX)as Bp;rewrite<-ByteS in Bp.
destruct(evaluate_invariants _ _ _ _ StartRun)as(Dy&_&By&_).
pose proof(f_equal(@memaddrs _ _)Head:memaddrs head=memaddrs y)as Dh.
pose proof(f_equal(@be _ _)Head:be head=be y)as Bh.
assert(AtHead:Yr9 head dir(w2n tx)parts records zones ix).
{ refine(YPL s head dir _ _ _ _ _ hp top Frozen Ms Php Ptop Grow _ _(Names(strlit "bal_accounts")ltac:(cbn;tauto)) (Names(Yag false)ltac:(cbn;tauto))_).
- congruence.
- congruence.
- intros b len Pc a In;exact(Keep b len(or_introl(ex_intro _ hp(conj Php Pc)))a In). }
split;[exact(YhaI _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(t0&New&_&Name&Ready).
exists t0,parts,records,zones,ix;split;[exact New|split;[exact Name|split;[exact Ready|]]].
intros v q LiveH b len Pc c n0 Seg.
destruct(YjNW s head w item LiveP WsH(fun b0 l0 I=>Keep b0 l0(or_intror I))v q LiveH)as(-> & ->).
destruct Frozen as(h&Old&_).
assert(Pp:frozen_piece s dir parts records zones ix b len).
{ exists h;split;[exact(proj1 Old)|destruct Pc as[J|I];[left|now right]].
refine(YxF s head h t0 dir parts parts records zones Old _ b len J).
intros b0 l0 J0 a In;exact(Keep b0 l0(or_introl(ex_intro _ h(conj(proj1 Old)(or_introl J0))))a In). }
exact(proj2(proj2(proj2(Pieces b len Pp)))w item LiveP c n0 Seg).
Qed.
End QcyZ.
Module Qcya.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb.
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
Import QT Qah QQ QaH Qgk QAi Qac Qai QJ QaU Qab QQt QcG QkY QfF QN QG Qby Quf QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Q4B QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX.
Import Qcwq Qcwr QcxO QT8 QcwD QaX QaU QU6 QZg QmH Qhv QkV.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyS Qcxn Qcxl Qcxj Qcxq QcyX QcyZ.
  Theorem YjQb input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QZg.Y9N start x p msg ->Yj6k start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj28 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YjNl input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&Entry&Inc&Open&_&_&_&Warm&Reads).
destruct Launch as(s&z&o&ls&rt&ch&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&_&_&_&_&_&_&_&_&_&_&PX&_).
pose proof(Y9M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct(YjQa input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs0 StartRun Head Cut Reads)as(Limit&Layout).
pose proof Open as(_&_& (_&_&_&Links&_) &_).
exact(proj1(YjQZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child D U P Seeds Setters Auth Transfers At Rp Orders Open Warm Links Prep PX Store Same Snap Txs0 StartRun Head Cut CutH Limit Layout)).
Qed.
End Qcya.
Module Qcyb.
  Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QeW QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs.
Import QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qwt Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qap QN Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QgW QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv Qai QeW QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna QeW Qng QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 Qbp QaP Qjv Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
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
Import Qgr QaM Qai QeW QJ QN QG QmN QS7 QkV QbL Qh5 QhK QcJ Qn8 Qab Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeW Qn6 QqK QpX.
Import Qbu.
Import Qrs QcSW.
Import Qceo Qcep Qne Qq1 QqG Qoz Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Qas Qj5 Qa3 QaP QaH Qai Q1a Qlj QgQ Qh4 QcJ QcG QbL QfF QN QG Qa2 Q0O QnZ.
Import FrameIterationWork.
Import Qcd4 Qcd1 Qcd2 Qcd3 Qat Qcd6 Qcfl.
Import QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QcZT QfI QcU5 QpB Qcs QJ.
Import BBCopy.
Import Qab QoF Qn8 QgZ Qbp QT Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qjo Q4B Q5m.
Import panSem.
Import Quf QhQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import Qjo Qhv QTO QcJ QZg Q5m QcyS.
    Import QcyU Qcya.
  Lemma YjQc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->Yfe start(lower+1) ->Ypb start lower.
Proof.
intros D start U P Seeds Rest Setters Auth Transfers Txs.
destruct(Ycd _ _ _ U P)as(Up&Pp).
pose proof(Yvd input ctxt s0 k lower D U P Seeds)as Systems.
assert(Seeds1:YbI start(lower+1))by(intros high H;apply Seeds;lia).
apply Yj6l;intros head At Time Undone.
destruct(Yj6q input ctxt s0 k lower head D Up Pp Setters Auth Transfers At Time Undone)as[Here|(x&y&p&msg&Rx&Run&Eq&Rp&Tx&Ty&Cases)];[exact Here|].
destruct Cases as[C|[I|(sys&b&first&Rs&_&Ts&B&First&Later&Packet)]].
- exact(YjQb input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time C).
- destruct(YjQU input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time I)as(child&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&_&_& (Here&_) &_).
exact Here.
- exact(Packet(YjQV input ctxt s0 k lower D Up Pp Systems Txs sys b first Rs Ts B First Later)).
Qed.
End Qcyb.
Module Qcyc.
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
Import QfL QMj Qjv QYN QfZ Qd5 Qb8 Q4Z QZ QT QkX QU Qbw QdK QdP QdX Qvr Qmv QBm QzU QcO Qaa Qap QaO QaK Qam QaG Qah QaI QmD QY4 QbP QaV QcDB QQ QaH Qd7 Qb7 Qcpj Q4B QZg QTY Qia Qsu Qtj Qac Qai QcoS Qij QdI QiX QeW QbB9 QJ Qab Qaj QhQ QcTQ QsG Qck QfF QY QN QVY QG QlS QNN QjX QbB8 Qk1 Qhy QgW QtT QtV Qak QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQd input ctxt s0 k x y head ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycj x ->reached QG.entry_call start Yb6P head ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl x ev 112=panSem.Word msg ->Yl x msg 136=panSem.Word(n2w 0) ->evaluate(Qck.start_call,x)=(None,y) ->Yx head=Yx y ->Y0V head.
Proof.
intros D start Site At Ev Cur Fr Floor Gap Ptr Flag0 Call End.
assert(Quiet:YiP x msg)by(exists(n2w 0);split;[exact Flag0|now left]).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Ye8 input ctxt s0 k QG.entry_call Ycj x(strlit "evm_empty")D Site(or_introl eq_refl))as Empty.
assert(Tick:clock x<>0).
{ intros Zero;pose proof Call as T;rewrite evaluate_eqn in T;cbn[Qck.start_call evaluate_body extra.OPT_MMAP]in T.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in T;[|discriminate T];rewrite Zero in T;discriminate T. }
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in Body.
assert(Inside:reached QG.entry_call start(Yh guestFn_frame_start)en).
{ assert(Enter:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh)by(exists[];auto).
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)). }
set(a:=(rec+n2w 24)%w:word 64).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Offset:w2n a=w2n rec+24)by(unfold a;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Away:Yfq ev rec a).
{ split;[intros i I E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia)|intro E];apply(f_equal w2n)in E;rewrite Offset,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Protected:forall u t r,reached(Yh guestFn_frame_start)en prologue u ->Yj u=Yj en ->evaluate(prologue,u)=(r,t) ->Yah r ->memory t a=memory u a).
{ intros u t r Visit E Run Flow;apply(YfXc input ctxt s0 k u ev msg a r t D(reached_trans _ _ _ _ _ _ Inside Visit));try assumption.
- rewrite(f_equal globals E:globals u=globals en);exact Ev.
- lia.
- left;lia.
- unfold Yl;rewrite(f_equal memory E:memory u=memory en);exact Ptr.
- change(YiP(Yj u)msg);rewrite E;exact Quiet. }
destruct(Y4x en z ev rec a ret Mx Empty Ev Cur Fr Gap Away Protected Body)as(Cz&Word).
pose proof(YfAG en z ev msg ret(proj1 Mx)Ev Ptr Flag0 Body)as Count.
destruct(YfAH _ _ Code Site)as(w&Val&Size).
assert(Data:memaddrs x a/\memory x a=panSem.Word w).
{ unfold Ybc in Val;cbn[eval]in Val;rewrite(YdQ x _ _ _ Cur)in Val.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Val;fold a in Val.
destruct(classical_dec _)as[Dom|Out]in Val;[|discriminate Val].
destruct(memory x a)eqn:Cell in Val;try discriminate Val;injection Val as<-;exact(conj Dom Cell). }
destruct Data as(Dom&Cell);right;exists w;pose proof(f_equal snd End:globals head=globals z)as G.
split;[|rewrite G,Count;exact Size].
apply(YOd head _ a _);[apply YdQ;now rewrite G|rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mx);exact Dom|].
rewrite(f_equal fst End:memory head=memory z),Word;exact Cell.
Qed.
  Theorem YjQe input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->exists x y p child msg,reached QG.entry_call start Ycj x/\evaluate(Qck.start_call,x)=(None,y) /\ Yj head=Yj y/\reached QG.entry_call start YaA p/\lower<=clock x/\lower<=clock y/\ (QZg.Y9N start x p msg \/QZg.YapQ start x p msg \/ (exists sys sc,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 sc/\Ya sc(strlit "m")msg/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YaA p/\lower<=clock sys/\ (system_entry_ready start sys ->YF x child/\Yl x child 112=panSem.Word msg/\Yl x msg 136=panSem.Word(n2w 0)))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yj2n start head(proj1 M)At)as(x&y&Rx&Run&Eq&Tx&Ty).
destruct(Yj2L input ctxt s0 k x lower D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]];[now left|now(right;left)|right;right].
destruct(YedQ input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdD _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yas _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YC QG.entry_call start(lower+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(YOn start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(Yj1p input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(YhhU input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8c input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdQ;rewrite Gz;exact Key).
destruct(YbT _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybr _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YF;rewrite Gs,Gz;exact KeyEv|].
split.
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
  Definition YjQf(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->cut<=clock sys ->reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Y09 Yk2 b Yof first sys ->system_entry_ready start sys.
Definition YjQg(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=forall head x y p msg,reached QG.entry_call start driver head ->cut<=clock head ->Yl3 head ->reached QG.entry_call start Ycj x ->evaluate(Qck.start_call,x)=(None,y) ->Yj head=Yj y ->reached QG.entry_call start YaA p ->cut<=clock x ->cut<=clock y -> (QZg.Y9N start x p msg \/QZg.YapQ start x p msg) ->Yj6k start head.
Lemma YjQh(start s:state 64 HostMemory.HostMemory)child:Yj6k start s ->YF s child ->Y74(dec_clock(Ydf s))child.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts)Ev.
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&Bounds&_&_&_&_&Ml&_&_&_&_&_&Protected&_&_&_& ((_&Links) &_) &_).
destruct Protected as((Bank&_) &_&_&_&Chains).
destruct Bank as(ev&rec&tail&root&stack&Ex&_&Ch&_).
pose proof Ex as((Ev0&Cur0&_) &_& (ev1&rec1&Act1&_&Fr1&_)).
change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Ev0;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev1))in Act1.
unfold YF in Ev;rewrite Ev in Ev0,Act1;injection Ev0 as<-;injection Act1 as<-.
destruct(Chains child rec tail(conj Ev(conj Cur0 Ch)))as(_&_&_&address&lo&prior&_&Live&_).
pose proof(YXP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior Live)as L.
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
split;[exact(Ycc s(dec_clock(Ydf s))eq_refl Links)|split;[exact Bounds|split;[|split;[exact Fr1|exact(Ml child Ev)]]]].
exact(Y8G(Ydf s)(dec_clock(Ydf s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
Qed.
Theorem YjQi input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yih start cut ->YjQf start cut ->YjQg start cut ->Yj3y start cut.
Proof.
intros D start U P Setters Auth Later Packets s child At Time Done Root Ev Busy.
destruct(YjQe input ctxt s0 k s cut D U P At ltac:(lia))as(x&y&p&kid&msg&Rx&Run&Eq&Rp&Tx&Ty&Cases).
destruct Cases as[C|[O|(sys&sc&Rs&_&_&_&Ts&Flag)]].
- exact(YjQh start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_introl C))Ev).
- exact(YjQh start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_intror O))Ev).
- exfalso;apply Busy.
destruct(Yj6d input ctxt s0 k sys cut D U P Rs Ts)as(b&first&B&First&_&Ready&Next).
assert(Entry:system_entry_ready start sys)by(destruct Next as[<-|N0];[exact Ready|exact(Later sys b first Rs Ts B First N0)]).
destruct(Flag Entry)as(Act&Link&Zero).
destruct(YiQN input ctxt s0 k x cut D U P Setters(proj1 Auth)Tx Rx)as(ev&rec& (E&Cur&_) &Gap&_&Fr&Floor).
unfold YF in Act;rewrite Act in E;injection E as<-.
assert(MG:Yx s=Yx y)by(change(Yx(Yj s)=Yx y);rewrite Eq;reflexivity).
pose proof(YjQd input ctxt s0 k x y s kid rec msg D Rx At Act Cur Fr Floor Gap Link Zero Run MG)as Same.
exact Same.
Qed.
End Qcyc.
Module Qcyd.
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
Import Qjv QYN QmW QJs Qcya Qhv QcyS Qcyc Quf Qai QeW QJ QhQ QcTQ QsG QcJ QN QG QkV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->YjQg start(lower+1).
Proof.
intros D start U P Seeds Systems Txs Pack Setters Auth Transfers head x y p msg At Th _ Rx Run Eq _ _ Ty[C|O].
- exact(YjQb input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th C).
- destruct(YjQU input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th O)as(child&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&_&_& (Packet&_) &_).
exact Packet.
Qed.
  End Qcyd.
Module Qcye.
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
Import Qgd Qsu QCY Qcyc Quf Qai QeW QJ QhQ QcTQ QsG QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQk input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1+1) ->Yih start(cut+1) ->Yit start(cut+1) ->Ynp start(cut+1) ->YXO start(cut+1) ->Yj3x start(cut+1+1) ->YjQf start(cut+1+1) ->YjQg start(cut+1+1) ->YXO start cut.
Proof.
intros D start U P Setters Auth Sites Warm Above Open Later Packets.
assert(U2:YC QG.entry_call start(cut+1+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YB QG.entry_call start(cut+1+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
pose proof(Ym0 start(cut+1) (cut+1+1)ltac:(lia)Auth)as Au.
assert(Roots:YM1 start(cut+1))by(intros s Late At;exact(YGG input ctxt s0 k(cut+1)D Setters(proj1 Auth)Sites U P s ltac:(lia)At)).
exact(Yj46 input ctxt s0 k cut D U P Roots Warm Above Open(YjQi input ctxt s0 k(cut+1+1)D U2 P2(YiC _ _ Setters)Au Later Packets)).
Qed.
End Qcye.
Module Qcyf.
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
Import Qgd QmW Q4Z QcyU QTO Qhv Qcyb QCY QtX Qcyd Qcyc Qcye Quf Qai QeW QJ QOt QhQ QcTQ QsG QjG QcJ QN QG QgW QtT QkV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQl input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1+1) ->Yih start(cut+1) ->Yit start(cut+1) ->Yit start(cut+1+1) ->YbI start(cut+1) ->Yhq start(cut+1+1) ->Yfe start(cut+1+1) ->YoU start(cut+1) ->Ynp start(cut+1) ->YXO start(cut+1) ->YXO start cut.
Proof.
intros D start U P Setters Auth Sites Transfers Seeds Pack Txs Meter Warm Above.
assert(U2:YC QG.entry_call start(cut+1+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YB QG.entry_call start(cut+1+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Seeds2:YbI start(cut+1+1))by(intros h B;exact(Seeds h ltac:(lia))).
pose proof(Yvd input ctxt s0 k(cut+1)D U P Seeds)as Systems.
pose proof(YjQc input ctxt s0 k(cut+1)D U P Seeds Pack Setters Auth Transfers Txs)as Heads.
assert(Later:YjQf start(cut+1+1)).
{ intros sys b first Rs Time B First Next.
exact(proj1(YjQV input ctxt s0 k(cut+1)D U2 P2 Systems Txs sys b first Rs Time B First Next)). }
exact(YjQk input ctxt s0 k cut D U P Setters Auth Sites Warm Above(Yj49 input ctxt s0 k(cut+1)D U P Seeds Heads Meter)Later(YjQj input ctxt s0 k(cut+1)D U2 P2 Seeds2 Systems Txs Pack Setters Auth Transfers)).
Qed.
End Qcyf.
Module Qcyg.
Import Qj5 QnN Qn2 QbF QaH QmV Qng QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import QT QbF QJ QN Qap QjF QcK.
Import extra.
Import Qab Q17 Q0u QcK QyN QHK Qa7.
Import ffi.
Import lemmas.
Import QAw Qww Qa7 Qa3.
Import ProtectedGlobal.
Import QbX QfF.
Import QiB Qdx QAR QcTJ Qa2.
Import QT QN QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QbF.
Import SiteTracker.
Import QiK QjF QT Qil Qap QbCE QbC7 Q8R QJ Qab Qdx QN Qbtt Qbtn Qa2 QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap Qk2 QVF QbC7 QbC8 QbC9 QbCA QbCB QbCC Qbtn Qbto Qbtp Qbtq Qbtr Qbts.
Import QaQ Qq3 SiteEm QJ QN QT.
Import Qbtz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcoR.
Local Opaque evaluate Yi guestAst.
End Qcyg.
Module Qcyh.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ QaH.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qgr QmN.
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
Import Qab QaH.
Import SourceSemantics.
Import QbX.
Import list.
Import Parameters.
Import QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QcTN QcoR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
End Qcyh.
Module Qcyi.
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
Import List.
Import ListNotations.
Import Qas QaX Qab QcIe QcIg Qat Qdx QZJ Qap QN QT QbF QaH Qgk QyN QJ Qad7.
Import QfF.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
      End Qcyi.
Module Qcyj.
Import Qceg Qced QcdM Qcjx Qbz Qcjt Qh5 QaE Qcji Qcjy QJ QfF Qcjz QchB QfL QTI Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qcks Qckm Qan Qaz Qcjw QGS Qt5 QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ QfF Qgk Qa5 QaH QkY QkS QaD Qb3 Qas QhN QZ Qac Qaa Qby QfA Qad Qai Qah QT QN QU QaT Qat QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QsP QAm Qcje Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ QPu QbB QvP QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag.
Import alignment.
Import HostMemory.
Import QyK QsP QU9 Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf QY Qab QU QbB QvP Qb3r QkM QaD Qdw Qb3 Qas Qt5 QfA QaQ Qby QJ Qaz QaE QZ Qh5 QaH QhN Qaa Qbz Qah Qa5 QQ Qac Qad QkS Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 QcbJ Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ QPu QbB QvP QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag.
Import alignment.
Import HostMemory.
Import QyK QsP QU9 Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 QUd QaX QaM QQ Qg6 QqE QbB QyH QJ Qab Qdw QN Qby Qbb Qad Qvl QER QZ6 Qb3m.
Open Scope N_scope.
Import QaD Qbv QzZ Qby Qad Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnL QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz Qaf Qgk QY Qah Qai QaH QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QyH QaX QZ QMq Qa4 Qac.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QbX QaM QcZ Qa5 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import Qac Qah.
Import lemmas.
Import QZ Qan.
Import alignment.
Import QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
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
Import QiB QaH.
Import QbX.
Import Qg6.
Import QBz Qbv.
Import Q5r Qaa Qby QaD Qaz QN QT QJ Qaf Qag QbB QU QG QQ QY Qbw QaX Qa5 Qad Qac Qah QaT QZ Qan QaI Qab Qat QMq QfF Qgk Qa4 Qas QqE QyH Qvl.
Import ffi.
Import QbB.
Import QY Qbw QaX Qad Qah QaT QZ.
Import Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QiB QbX QaM QcZ Qa5 QN QT QJ Qaf QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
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
Import QbX QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import Qai QZ Qgk.
Import QBz Qbv.
Import Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qdw Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab QZ Qh5 Qas Qaa Qac QaE Qa5 Qaz QN QT Qaf QhN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qg6 QaX QRK QkY QJ Qaf.
Open Scope N_scope.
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
Import QT Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaD QaH QcZ Qaz Qai Qaa.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import QG QQ QY Qbw QaX Qa5 Qad Qac Qah QaT QZ Qan QhI QaI QbY Qab Qat QfS QaE Qa9 Qau QbX QMq QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww.
Import QyH QUk Qvl QHu QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QZ QQf QMq Qbw Qav Qbk QaE Qau Qat Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz QaI QNI QYN Qb1F QaD QZ Qbk QQ QaH Qgk Qac QJ Qab Qdw QfF QY QN Qby.
Import Base.
Import Qas QZ Qan Qbk QaM Qgk Qaf QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qaa Qah QQ QaH Qac Qai QJ Qab Qdw QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qdw QZg Qcoi QNI QdO Qb5 QlO QkP.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qcp Q0O QnZ Qb3 Qcfk Qcd4 Qcd1 Qcd2 Qcd3 QnJ Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qla Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE Qaz Qbz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qa5 Qbb QcZ Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qan Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf Qav QG2 QHj QG QaH QT QU Qaa Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee Qbv QR7 Qvr.
Import Qad Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qbw QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL QcZ Qah QfF Qvl QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QaE QnT Qas Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM Q6Z QtL QDq.
Import Qdw ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qaf Qa3 QaP Qab QU QaD.
Import Qap Qaa FrameIterationWork.
Import QY QeG Qag Qcs Qjc QcG QkS Qby Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import Qdw.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QER QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM Qa5 QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QcZ Qg6 QyH Qvl QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QbB QME Qbz QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QEH Qau.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk QbRy Qac Qbw Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ Qbb QCJ Qcs QzL Qbv QbLt QcZX Qaa Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qpd Qgs QaI Qaz QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq QmW Qkh QZ Qaa Qab Qac QfW Qfp Ql5 Qan QfY Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import QZ Qgr Qsm QaM QnE Qgs QoX QmN QcIP Qbb QS7 QDM QkV Qa5 Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas QU Qdv Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qqt QhK Qn6 QqK Qi4 QcG QN QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp Qyo QfI QcG QkP Q7Y QWZ QaH.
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
Import Qc3z QSB QbY QT Qag QU QJc QqO QuY Qan Qah QaI QcII QQ Qac Qai Qaf QJ QnE Qab QXX QY QN QG Qaz Qbz QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5 Qa5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 QXB QUI QaM Qdc QbB ProtectedGlobal Qbw QaX Qa5 QhI QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qbz Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QhN QaQ QT Qag QU Qan QQ Qaf QJ QN QED Qat Qau QiN QaE QZ Qaa Qas QG QY Qai QaT Qav Qad QDm Qt5 QNq QWZ Qla QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P Q9C Qhv QSB Qvy QnE QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qvy Qh5.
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
Import Qah QcIQ QQ Qai QJ Qa5 QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH QcZ Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import Parameters.
Import QG QQ QY Qbw QaX Qa5 Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qan QhI QaI QbY Qab Qat QfS QaE Qa9 Qau.
Import alignment.
Import QbX QMq QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww.
Import QyH QUk Qvl QHu QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qbw Qav Qbk QaE Qau Qat Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QaI QNI QYN Qb1F.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qdw QER QZ6 Qxd QcbJ Qcp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR Qcoh QTI QcIQ QkV QIr.
Open Scope N_scope.
Import QT8 QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcwq QcxQ QZg QQp QGI QTx QPu QDM QcG Qcku QclH Qcli QclD QsP QcXy QLN QcZ QHu QAm Qclf QVe QWG QlZ QAD QcxT QcxU Qcxa Qcxb Qcxc Qcxd Qcxf Qcxg Qcxh Qcxi QcxL Qcxk Qcwp Qla QlT QmO QnJ Qcwo Qcfk QcxO.
Local Example deploy_index_check:keeps_key(Yag false)no_builder_init(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcxl.
  Theorem YjQm input ctxt s0 k cut(sc mid c midd:S)els lsd rtd val msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) -> (forall m0,Ya sc(strlit "m")m0 ->YbF sc m0) -> (exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\ forall t,later_words sc t ->Ydp t dir(Yc0(YhD t)tx)) ->YjMj start sc cut ->Y4r sc ->Yav sc ->YIu sc ->reached QG.entry_call start YcT sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybk els One ->let e:=set_locals els(dec_clock sc)in follows_route YpR YhO e Yd9 mid ->follows_route[seq_first;conditional_yes]Yd9 mid create_branch mid ->Ya mid(strlit "msg")msg ->let en:=set_locals lsd(dec_clock mid)in QJ.entry_call mid(strlit "account_deployable")YFz(Yh guestFn_account_deployable)lsd rtd ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),midd) ->cut+1+1<=clock midd ->reached create_branch mid QcZ.creation_body c ->Yj c=Yj midd ->Ya c(strlit "msg")msg ->exists bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base,YOF start(cut+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall a,YD msg 176 a ->memory c a=memory sc a).
Proof.
intros D start U P WarmSc AreaSc Facts Reserve SiteLinks FeeSite Rsc Enter e Steps1 Pick Mw en EnterD RunD Time DC Same Mc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybk e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(YdD _ _ _ _ _ Steps1)as VisitMid.
pose proof(YdD _ _ _ _ _ Pick)as ToBranch.
pose proof(reached_trans _ _ _ _ _ _ At VisitMid)as Rmid.
pose proof(reached_trans _ _ _ _ _ _ Rmid ToBranch)as Rbranch.
assert(ToDep:reached create_branch mid(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]).
pose proof(reached_trans _ _ _ _ _ _ Rbranch ToDep)as Ren.
pose proof(Yas _ _ _ _ ToDep)as Tw.
pose proof(evaluate_clock _ _ _ _ RunD)as Td.
pose proof(Yas _ _ _ _ VisitMid)as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yas _ _ _ _ Path0).
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
destruct(Ymg input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YxD input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YE bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(Yhqh sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:Yhqf sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2I input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqz base key).
assert(Full:YaV sc bs tx msg0 fence first owns0)by exact(Yiqy sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(YeqZ e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYm _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(YibF start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeV tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YDj sc e tx log eq_refl OwnJ)). }
pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YTc e mid Yd9 msg0 ptr Ce NamedE Region Cell Steps1)as(_&Mmid&CellMid&_).
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
destruct(YjNa mid mid msg ptr Mmid CellMid ToBranch Pick)as(Zero&_).
assert(Null:Yl mid msg 24=Word(n2w 0))by(rewrite CellMid,Zero;reflexivity).
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YN5 e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YCm key0(Reflected key0 In)e mid Yd9 packet fp sp Ce Arena Ordered Steps1). }
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbH _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YCm key0(Yihw key0 H)e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(YenC e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihX start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YE bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
set(owns:=Yai owns0 packet stop)in*.
pose proof(path_mapped _ _ _ _ M Rmid)as Mmap.
assert(SFrame:table_heap_frame sc mid packet stop)by(destruct Heap;constructor;assumption).
assert(PlBs0:w2n pl<=w2n bs)by lia.
assert(Incl0:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns0 b0 len)by(intros b0 len Own;exact(or_introl(or_introl Own))).
assert(ProtectBase:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->owns b0 len).
{ intros b0 len[R|R];[left;exact(Incl0 b0 len R)|right;exact R]. }
pose proof(Yho6 sc mid els ptr bs tx msg fence first packet stop owns0(YN _ _(proj1 M)_ _ Rmid) (Incl0 _ _ ltac:(left;left;left;auto))Cold Full Target(proj2 Dest)Heap Room ltac:(lia)Mmid Null lsd rtd EnterD)as Operand.
assert(Src:QAD.wrapper_packet_origin start(cut+1)(Yh guestFn_account_deployable)en msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch ToDep)))))))). }
assert(NamesMid:YbC mid log).
{ destruct(proj1 Journal)as(J1&Cap1);unfold YbC;rewrite !GKeep by(unfold Yr3;cbn;tauto);exact(conj J1 Cap1). }
pose proof(YhoB sc mid els ptr msg packet stop Target(proj2 Dest)Heap Room Null)as Place.
pose proof(YgR mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ eq_refl Init)as RegEn.
  destruct AreaSc as(tx2&dir2&Ts2&Dir2&Area).
rewrite Ts in Ts2;injection Ts2 as<-.
pose proof(proj2 RegEn)as(hpr&psr&rsr&zsr&_&_&_&_& (_&DirEn&_) &_).
assert(dir2=dir).
{ assert(E2:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals sc)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
change(FLOOKUP(globals mid)(strlit "bal_accounts")=Some(ValWord dir))in DirEn;rewrite DirEn,Dir2 in E2;now injection E2. }
subst dir2.
assert(Later:later_words sc en).
{ split;[|split;[exact(table_memory_domain _ _ _ _ SFrame)|split;[exact(table_byte_order _ _ _ _ SFrame)|]]].
- exists packet,stop;split;[exact(table_heap_before _ _ _ _ SFrame)|split;[exact(table_heap_after _ _ _ _ SFrame)|split;[exact Align|split;[exact Bound|]]]].
intros a _ High;exact(table_older_words _ _ _ _ SFrame a High).
- intros k0 I;destruct I as[<-|I];[exact(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto))|].
apply Keys;cbn in I|-*;tauto. }
pose proof(WarmSc msg Named)as WarmS.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(LoadSame:forall u v:state 64 HostMemory.HostMemory,(forall a,YD msg 176 a ->memory v a=memory u a) ->YbF u msg ->YbF v msg).
{ intros u v K W;unfold YbF,load_table in*.
rewrite !K by(unfold YD;rewrite Yq by lia;lia);exact W. }
assert(WarmEn:YbF en msg).
{ apply(LoadSame sc en);[|exact WarmS].
intros a(_&High);apply(table_older_words _ _ _ _ SFrame a);lia. }
destruct(YjNe(YhD en)bs pl rows n bo arr tx log buf ws dir floor msg fence first _ packet _ en RegEn(Area en Later)WarmEn FloorBound)as(extra&parts&records&zones&ix&OwnR&FrozenEn&Pieces).
set(owns1:=fun b0 len=>owns0 b0 len \/extra b0 len).
assert(Wider:forall b0 len,Yai owns0 packet stop b0 len ->Yai owns1 packet stop b0 len)by(intros b0 len[R|R];[left;left;exact R|right;exact R]).
assert(RegEn1:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai owns1 packet stop)packet(w2n stop-w2n packet)).
{ split;[|exact(proj2 RegEn)].
apply(YXw en bs tx msg fence first _ _ OwnR);intros b0 len[[R|R]|R];[left;left;exact R|right;exact R|left;right;exact R]. }
assert(Operand1:Y45 en bs tx msg fence first(Yai owns1 packet stop)).
{ destruct Operand as((key0&room0&K0&O0& (Sz&Q0)) &Cell0);split;[|exact Cell0].
exists key0,room0;split;[exact K0|split].
- apply(YXw en bs tx msg fence first _ _(Y3Q en bs tx msg fence first _ _ O0 OwnR)).
intros b0 len[[[R|R]|R]|R];[left;left;left;exact R|right;right;exact R|left;left;right;exact R|left;right;exact R].
- split;[exact Sz|intros a I;destruct(Q0 a I)as(b0&len& [O|O] &C);exists b0,len;split;[left;exact(Wider b0 len O)|exact C|right;exact O|exact C]]. }
assert(Incl1:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns1 b0 len)by(intros b0 len Own;left;exact(Incl0 b0 len Own)).
set(watch:=fun a=>(exists b0 len,frozen_piece en dir parts records zones ix b0 len/\YD b0 len a) \/YD msg 176 a).
pose proof(proj1 RegEn)as(hpo&_&_&_&_&_&_&_&TxFence&FenceMsg&MsgFirst&_).
assert(WatchLow:forall a,watch a ->w2n pl<=w2n a).
{ intros a[(b0&len&Pc&L&_)|(L&_)];[destruct(Pieces b0 len Pc)as(_&Lo1&_)|];lia. }
assert(WatchHigh:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a[(b0&len&Pc&_&H1)|(_&H1)];[destruct(Pieces b0 len Pc)as(_&_&Hi1&_)|];lia. }
assert(WatchOwned:forall a,watch a ->exists b0 len,owns1 b0 len/\YD b0 len a).
{ intros a[(b0&len&Pc&C)|(L&H1)].
- exists b0,len;exact(conj(or_intror(proj1(Pieces b0 len Pc)))C).
- exists fence,(w2n first-w2n fence);split;[apply Incl1;right;split;reflexivity|unfold YD;lia]. }
destruct(deployment_journal_seed input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 watch D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)WatchLow Incl1 WatchOwned en midd val packet stop Operand1(YenT sc mid els tx msg bs fence first packet stop owns0 Storage0 Cold Full(Incl0 _ _ ltac:(left;left;right;right;right;right;right;auto))Heap Room)NamesMid(YhoA sc mid els ptr msg fence packet stop Target(proj2 Dest)Empty Heap Room Null)Null Place(Yhnx mid en _ _ _ _ _ eq_refl(Yg43 sc mid bs tx msg fence first packet stop SenderRegion SFrame Room))Src Ren RunD ltac:(lia)Room Span WatchHigh RegEn1)as(SeedD&Watched).
assert(FeeMid:nonce_fee tx log fence mid).
{ destruct Owned as(world&item&_&_&_&_&G).
refine(Qclf.fee_rows_growth sc mid bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
- left;right;auto.
- apply GKeep;unfold Yr3;cbn;tauto.
- exact(YMl _ _ _ e sc eq_refl(conj FeeStart(Yitq e bs tx fence Cold Storage0))). }
assert(FeeD:nonce_fee tx log fence midd).
{ exact(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)input ctxt s0 k(cut+1)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en midd val D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Src Ren Room ProtectBase BSKey KeyLog ltac:(lia) (proj1 Operand)RegEn RunD ltac:(lia) (YMl _ _ _ mid en eq_refl FeeMid)). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)SpBs).
assert(BagE:Yrb en bs pl rows n bo arr tx log buf msg fence first).
{ destruct(YibB e bs pl rows n bo arr tx log buf msg fence first owns0 Full Incl0 LowBs BSKey ltac:(lia) (proj1 Journal)Storage0(proj2 FeeStart) (creation_cache_frame sc e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Heap as[Hp New Align0 Span0 _ _ Dom Byte Older].
exact(YiSM e en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Align0 Span0 Dom Byte GKeep BsLog ltac:(lia) (fun a _=>Older a)Old). }
destruct(deploy_keeps_caches input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 en midd val packet stop D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Incl1 Operand1 NamesMid Place Src Ren RunD ltac:(lia)Room Span RegEn1(Ycc mid en eq_refl(Yib5 e mid bs tx msg fence first packet stop owns0 Full Heap(proj1 FeeStart)))BagE(process_exit_frame start mid en bs arr tx msg fence first packet eq_refl Placed))as(RegD&LinksD&BagD&ColdD&ExitD&BackD).
assert(Digits:w2n(YE bs)+59<=w2n tx)by lia.
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,(Yai owns1 packet stop).
split.
2:{ intros a C;pose proof C as(_&High).
rewrite(f_equal(@memory _ _)Same:memory c=memory midd),(Watched a(or_intror C)).
apply(table_older_words _ _ _ _ SFrame a);lia. }
unfold YOF.
split;[exact Nib|split;[exact SpPl|split;[exact PlBs|split;[exact(fun b0 size I=>Wider b0 size(ProtectBase b0 size I))|split;[exact(proj2 Journal)|split;[exact BSKey|split;[exact KeyLog|]]]]]]].
split;[|split;[exact Room|split;[exact Span|split;[exact Mc|]]]].
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch DC)))))))). }
split;[exact(Yhq3 midd c bs tx log msg fence first _ Same SeedD)|].
split;[exact(Ycc midd c Same LinksD)|split;[exact(YMl _ _ _ midd c Same FeeD)|]].
assert(LogTx:w2n log+YP<=w2n tx)by lia.
split;[destruct BagD as(w&kb&X&Pack);exists w,kb,X;exact(YiQx midd c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BsLog LogTx Same Pack)|].
split;[exact(process_exit_frame start midd c bs arr tx msg fence first packet Same ExitD)|].
split;[exact(YgR midd c bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Same RegD)|].
split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split;[exact Digit|split;[exact KeyBo|]]]].
pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom)as G1.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom)as G2.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom)as G3.
exact(conj G1(conj G2(conj G3(proj2 Bound)))).
Qed.
End Qcyj.
Module Qcyk.
Import Qceg Qced QcdM Qcjx Qcjt Qh5 Qcji Qcjy QJ Qaj QfF Qcjz Qbr4 Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qcks Qckm QdZ Qan Qaz Qcjw QGS Qt5 QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ QfF Qgk QaH Qavj QkY QaD Qb3 Qas Qae Qac Qby QfA Qad Qai Qah QT QN QU QaT Qat QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QAm Qcje Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP Qac Qai QJ QkY QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkM Qag.
Import alignment.
Import HostMemory.
Import QyK Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QkM QaD Qb3 Qas Qt5 QfA QaQ Qby Qae QJ Qaz Qh5 QaH Qah QQ Qac Qad Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 Qxd QSj.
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
Import QaD Qas QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP Qac Qai QJ QkY QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkM Qag.
Import alignment.
Import HostMemory.
Import QyK Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 Qag QU Qb3 QUd QaX QaM QQ Qg6 QqE QbB QJ Qab QN Qae Qby Qbb Qad.
Open Scope N_scope.
Import QaD QzZ Qby Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qaj QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz Qgk QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QaX QMq Qa4 Qac Qavj.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QgE QbX QaM Qaj QcZ Qd7 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import QG QQ Qaj.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qan.
Import alignment.
Import Qof QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import QBz.
Import Q5r Qby QaD Qaz QN QT QJ Qag QbB QU QG Qaj QQ QY QaX Qae Qad Qac Qah QaT Qan QaI Qab Qat QMq Qd7 Qof Q7e QfF Qgk Qa4 Qas QgE QqE.
Import ffi.
Import QbB.
Import QY QaX Qae Qad Qah QaT.
Import Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QiB QgE QbX QaM Qaj QcZ Qd7 QN QT QJ QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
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
Import QU QgE.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import Qai Qof Qgk.
Import QBz.
Import Qd7 Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab Qh5 Qas Qac Qaz QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd7 Qg6 QaX QkY QJ.
Open Scope N_scope.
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
Import QT Qai QJ QY QN QG.
Import words.
Import Qby QaD QaH QcZ Qaz Qai.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import QG Qaj QQ QY QaX Qae Qad Qac Qah QaT Qan QhI QaI QbY Qab Qat QfS Qa9 QbX QMq Qd7 Qof Q7e QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbb Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QQf QMq Qav Qbk Qat Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz Qd7 QaI QNI Qb1F QaD Qbk QQ QaH Qgk Qof Qac QJ Qab Qaj QfF QY QN Qae Qby.
Import Base.
Import Qas Qan Qbk QaM Qgk Qof QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qah QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qcp Q0O QnZ Qb3 QdZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qtj Qbb QcZ Qbk QIZ Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE.
Import Qaj.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qan Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG QaH QT QU Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee QR7.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qd7 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL QcZ Qah QfF Qof QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QnT Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab QU QaD.
Import Qap FrameIterationWork Qaj.
Import QY QeG Q8o Qag Qcs Qjc QcG Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QgE QcZ Qg6 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QbB QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QEH.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk Qae QbRy Qac Qd7 Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ Qbb QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qad Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI Qaz QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh Qab Qac QfW Qfp Ql5 Qae Qan Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr Qsm QaM Qgs QoX Qae QmN QcIP Qbb QS7 QDM QkV Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas QU Qdv Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qaj Qqt QhK Qn6 QqK Qi4 QcG QN QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne QdZ Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp QfI QcG Q7Y QWZ QaH.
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
Import Qc3z QSB QbY QT Qag QU QJc QqO QuY Qan Qah QaI QcII QQ Qac Qai QJ Qab QXX QY QN QG Qaz QcIL QcIP Q6K Q1J QKn Qc3y QkV Qh5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 Qaj QXB QUI QaM Qdc QbB ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QaQ QT Qag QU Qan QQ QJ QN QED Qat QiN Qas QG QY Qae Qai QaT Qav Qad QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P Q9C Qhv QSB QTd QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qh5.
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
Import Qah QcIQ QQ Qai QJ QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH QcZ Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import Parameters.
Import QG Qaj QQ QY QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import Qan QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QMq Qd7 Qof Q7e QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbb Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QQf QMq Qav Qbk Qat Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qd7 Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QaI QNI Qb1F.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qxd Qcp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR QcIQ QkV.
Open Scope N_scope.
Import QT8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcwp QclL QclM QclN Qcly QclD Qcen QcmN Qcm1 QSE QcZ QDM QJm QLN Qclf QZg.
Import QWG QAD QcxU Qcxc Qcxd Qcxf Qcxg Qcxh Qcxi Qcxj QFo.
  Theorem YjQn input ctxt s0 k cut(c w o t:S)lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->base b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->QAD.wrapper_packet_origin start cut QcZ.creation_body c msg packet ->reached QG.entry_call start QcZ.creation_body c ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Ya c(strlit "msg")msg ->YEr c bs tx log msg fence first base ->Yav c ->nonce_fee tx log fence c ->Yrb c bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start c bs arr tx msg fence first packet ->YbK c bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet(w2n stop-w2n packet) ->caller_path(Ypy(strlit "process_message"))YfG w QcZ.creation_body c ->let en:=set_locals lw(dec_clock w)in reached YfG w Ycq en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Ycq en YaA p ->cut+1<=clock p ->Yav p.
Proof.
intros D start U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Root Room Span Name J0 Ln FeeC Bag Before Reg AtBind en WP Men Ro MO Mo Ent Run p EP Time0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(Yas _ _ _ _ WP)as Tw.
pose proof(Yas _ _ _ _ EP)as Tp.
assert(SiteTime:cut<=clock w)by(change(clock en)with(clock w-1)in*;lia).
assert(Ren:reached QG.entry_call start Ycq en)by exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ AtBind)WP)).
destruct(creation_prefix_registered input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(InitEn&LinksEn).
destruct(creation_prefix_caches input ctxt s0 k cut c w en msg packet bs pl rows n bo arr tx log buf fence first base stop D U P Src Name J0 Ln BsLog ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 InitEn) (Protect _ _(or_intror(conj eq_refl eq_refl)))Span Before)as(BagEn&ColdEn&PlacedEn&PrefixBack).
pose proof(creation_prefix_fee input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo BSKey KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeC)as FeeEn.
pose proof(proj1 InitEn)as(top&_&_&_&HpStop&Align&Max&BsTx&TxFence&FenceMsg&MsgFirst&TopFirst&_).
  assert(MsgLow:w2n msg+176<=scratchStart).
{ change(w2n Yy)with scratchStart in Max;lia. }
assert(U1:YC QG.entry_call start(cut+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YB QG.entry_call start(cut+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
assert(Tt:cut<=clock t)by(change(cut+1<=clock t)in Time0;lia).
destruct(Y3K input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt)as(Captured&Lay).
destruct(YRZ input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y8c ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbU key0 _(YbM key0 10)Yf3 Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
assert(HF:table_heap_frame en p top top).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbH _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Max;lia. }
exact(YtH en p bs tx msg fence first base top top(proj1 InitEn)HF LinksEn).
Qed.
End Qcyk.
Module Qcyl.
Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU Qah QQ QaH Qgk QAi Qai QJ Qab QQt QcG QkY QfF QY QN QG Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 QcwC Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD QaX Qa5 QZg QmH Qhv QkV Qbw QaI QRe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcxQ Qcxj Qcxl QZg QcD Qcxm QcxL Qcwp QcxP QmO QlO Qat Qcxn Qcyj Qcyk.
  Theorem created_launch_links input ctxt s0 k lower(x p:state 64 HostMemory.HostMemory)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock x ->QZg.Y9N start x p msg ->exists sc c child bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcT sc/\lower+1+1<=clock p/\reached YcT sc YaA p/\ YOF start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall b len,base b len ->wide b len) /\ YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yay p v q ->Yay c v q) /\ (forall a,YD msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\ Yav p/\(forall a,YD msg 176 a ->memory c a=memory sc a) /\Ya sc(strlit "m")msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yas _ _ _ _ EP)as T1.
pose proof(Yas _ _ _ _ WP)as T2.
pose proof(Yas _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yas _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjQm input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YR0 input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WordsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
pose proof(YjQn input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as LinksP.
rewrite<-Ep in LinksP.
destruct(YjNd input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as(wide&Inc&OpenS&Back&Msgs&Keeps).
rewrite<-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,child,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
exact(conj Rsc(conj TimeP(conj ToP(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj LinksP(conj WordsC Msc))))))))))).
Qed.
End Qcyl.
Module Qcym.
Import QdO QlT QcDB Qcoe Qby QaH Qai Qaa.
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
Import QG Qam QQ QY Qbw QgW QaX.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QfF Qgk Qij QaG Qap.
Import QVY Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker QaO QaK.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk Q4Z Qaa QaO QaK Qam QcDB Qij QVY QY4 QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qbw Qat Qby Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QaI QNI QYN Qb1F QZ QQ QaH Qgk Qac QJ Qab QfF QY QN Qby.
Import Base.
Import Qas QZ QaM Qgk QfF Qat QaK Qam QaO Qij Qby QiB QVY QcYc QcYd QT Qaa QaG Qah QQ QaH Qac Qai QJ Qab Qck QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas QZ QaG Qai Qat QQ QiB Qab QN QT QJ Qck QaH QG QZg Qcoi Q4Z Qaa QaO QaK Qam Qij QVY QY4 QNI Qap QcDB Qcos Qcot.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QTY.
  Theorem YjQo input ctxt s0 k lower(x:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ycj x ->lower<=clock x -> (forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->system_entry_ready start sys) ->exists p msg,Y9N start x p msg \/YapQ start x p msg \/exists child,YF x child/\Yl x child 112=panSem.Word msg/\Yl x msg 136=panSem.Word(n2w 0).
Proof.
intros D start U P Rx Tx AllReady.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yj2L input ctxt s0 k x lower D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists p,msg.
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]];[now left|now(right;left)|right;right].
destruct(YedQ input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdD _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yas _ _ _ _ Child)as Tps.
destruct(AllReady sys Rs ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YC QG.entry_call start(lower+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(YhhU input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8c input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMm p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMm p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdQ;rewrite Gz;exact Key).
destruct(YbT _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybr _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
exists child;split;[unfold YF;rewrite Gs,Gz;exact KeyEv|split].
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qcym.
Module Qcyn.
Import Qcph QhQ QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaa QcK QXH QGS QJ Qch QVV QJm Qx9 QSb QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaO Qam QaK Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 QcwC Qcvg QcwD Qib.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QcU1 QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX Qcwp Qcwq Qcwr QcxO QcvR QT8 QcwD QaX QZg QmH Qhv QkV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import List.
Import ListNotations.
Import QcIQ Qas QaX Qab QcIe QcIg Qat Qdg Qdx QZJ Qap QaK QaO Qam QZ QU Qac QQ QG QN QT Qar6 QaG Qbr Qah QY Qai QbF QaH Qgk QeW QyN Qch QJ Qaa Qad7 Qaj.
Import Qb04 QgE QBz QcJ6 QfF Qib Qay Qao.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import QcIQ QeW QN QG QkV QQ Qah Qai Qdg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT8 QZg Qcxl Qcxj Qhv QJm QcIQ Qcyl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YjQp input ctxt s0 k lower(x:state 64 HostMemory.HostMemory)p s o child t msg ls rt rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Yih start lower ->lower<=clock x ->reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrm,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->YH child ->w2n rec+104<=w2n child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Se Auth Time Rp Prep Tx Ro Msg Ep Enter Run(z&Store&Same&w&V)Fr Gap Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(U':YC QG.entry_call start(lower+1)).
{ intros q v f args b l h A B C E T;exact(U q v f args b l h A B C E ltac:(lia)). }
assert(P':YB QG.entry_call start(lower+1)).
{ intros tag v a b A T;exact(P tag v a b A ltac:(lia)). }
assert(Lp:lower<=clock p)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
assert(Lt:lower<=clock t)by(rewrite Ep in Lp;exact Lp).
destruct(YhsE input ctxt s0 k o ls rt t child lower D U' P' Ro Enter Run Lt msg Msg)as(Ptr&Ext&Ev&cr&Cp&Gp).
assert(Pa:YF p child)by(rewrite Ep;exact Ev).
assert(Pc:FLOOKUP(globals p)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Ep;exact Cp).
assert(Pv:Yl p child 112=panSem.Word msg)by(rewrite Ep;exact Ptr).
assert(Site:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(YeaN p)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
assert(Sv:Yl s child 112=panSem.Word msg).
{ destruct(Qay.Yaz YA preparation p)as(cost&Work).
destruct(YDx p s cost(proj1 Mp)Prep Work)as[(E&_)|(en&u&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- unfold Yl;rewrite(f_equal fst E:memory s=memory p);exact Pv.
- pose proof(path_mapped _ _ _ _ Mp Visit)as Me.
assert(A:YF en child)by(unfold YF;rewrite(f_equal snd In:globals en=globals p);exact Pa).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst In:memory en=memory p);exact Pv).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr en child _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Off:w2n(child+n2w 112)%w=w2n child+112)by(apply Yq;pose proof(proj1 Cells);lia).
assert(CutU:lower<=clock u)by(pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Prep Call);lia).
pose proof(Yj6T input ctxt s0 k lower D U' P' Se(proj2 Auth)p en child cr Site Lp Pa Pc Fr Gp Visit In(ex_intro _ value(ex_intro _ u(conj Call CutU))))as Keep.
unfold Yl;rewrite(f_equal fst Out:memory s=memory u).
rewrite(YdyX en u child msg value(child+n2w 112)%w Me A L Cells Ext ltac:(pose proof(proj1 Fr);lia)ltac:(lia)Keep Call);exact L. }
destruct(Ybr _ _ _ _ Store)as(_&G);rewrite G in Cur.
destruct(YbT z x _ _ _ _(YdQ z _ rec 24 Cur) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
unfold Yl;rewrite Keep;[rewrite(f_equal fst Same:memory z=memory s);exact Sv|].
intros E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Lemma YjQq {F}(sc:state 64 F)els body m:code sc=Yi ->Ya sc(strlit "m")m ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]body els One ->Ya(set_locals els(dec_clock sc))(strlit "msg")m.
Proof.
intros C Named(vs&Args&Look&_);unfold Ya in Named;cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite C in Look.
assert(Fn:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP els(strlit "msg")=Some(ValWord m)).
injection Ls as Ls;rewrite<-Ls.
reflexivity.
Qed.
    End Qcyn.
Module Qcyo.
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjr QeO Qbt QaB QT QU Qap Qah QQ QbF Qbc QO5 Qda Qac Qaf QRS QJ QgY Qab Qic Qnu QY QaJ QN Qu2 QG QaT Qaj9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QQH.
Import QgY QaB.
  Theorem YjQr {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YH4 true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n a ->Qnz.YWj root start a ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")(Yoe(Yh guestFn_get_account_optional))s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi4L true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(YdaS s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start(Yoe(Yh guestFn_get_account_optional))u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(Qnz.YFZ s u key Addr Mark)as Au.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- rewrite<-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yi4L false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(readable_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(YdaS mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Qnz.Yf4B root start marked last key value a bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark(Qnz.YFZ mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite<-FirstMark;change(memory(Yj t)a=memory(Yj u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
Theorem YjQs input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->Qnz.YWj(Yh guestFn_get_account)s addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yd8B input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YxI in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YxI;exact(reached_root _ _)).
destruct(YMU _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as L0;destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
assert(Ms:mapped s)by(refine(path_mapped _ _ _ _ _ Root);split;[exact C|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
exact(YjQr _ s en mid key v addr bs pl rows n bo arr tx log builder msg fence first Ms Visit Ren Phase Key Floor Witness Get).
Qed.
End Qcyo.
Module Qcyp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QfZ Qbfd QbZ QDl QT QbLy QU QaE QQ Qba Qac QEa Qec Qab Qaj Qfc QbMs QbMr QaJ QN Qaz Qbz QaT QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QlS QblF QcIt.
  Theorem YjQt {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->YgS en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ Ycb en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ Ycb en st bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Warm a High). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YgtJ en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(YmF en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
intros a High.
rewrite(Yfr5 en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Warm a High).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
intros a High;rewrite Keep by exact High;exact(Warm a High). }
exact(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(fun _ _=>eq_refl))))))).
Qed.
End Qcyp.
Module Qcyq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q6h Q9Z Qaq.
Import QbZd QbiP QbiR Qbg4 QD8 QbZ QcK Qan Qah Qtt QmG QbF Qf2 QbN4 Qai QdF Qaf QY QG Qak Q1B QbZl QbiQ Qbfe Qbfd QbZZ QT QDz QU QaE QQ Qba Qac QJ Qab QbMs QN Qc5 Qaz Qbz QaT QFq QbMu.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Qnz QbN5 QZ Qap Qbr QaG QdI QyB QjF QcK QcS Qy5.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QT1 Q44 Qbk.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qby QcIz QcJ1 QbZn Qls QlS QcJ3 QcIp QcIx QbZ QEu QcIu QcJ2 QbN3 Qcyo Qcyp.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Theorem YjQu {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ynu tx sender \/YgS z bs tx msg fence first sender) -> (Ynu tx recipient \/YgS z bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached move en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym2 en z move commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ynu tx key \/YgS z bs tx msg fence first key)).
{ destruct(YId en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgT2 z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(_&_&_&_&High&_);exact High.
- destruct(YjQt z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(_&_&_&_&_&High);exact High.
Qed.
Theorem YjQv input ctxt initial k en fin value lower a bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->scratchStart<=w2n a ->YWj move en a ->R fin/\Ycb en fin bs tx msg fence first/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Ycb en x bs tx msg fence first/\memory x a=memory en a).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YfuL en fin P value M(conj Live(conj(fun X V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgQD x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Pass X V))).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Wz:YWj account z a).
{ intros u w rv In Body;exact(Witness u w rv(reached_trans _ _ _ _ _ _ Seen In)Body). }
assert(Out:R y/\Ycb z y bs tx msg fence first/\memory y a=memory z a).
{ destruct Safe as[K|K].
- destruct(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(YjQs input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first D Visit(proj1 Tz)key(or_introl(YfuJ z bs pl rows n bo arr tx log builder msg fence first key Tz K))Addr High Wz Run))).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(Y2g z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YjQs input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first D Visit(proj1 Tz)key(or_intror Tx)Addr High Wz Run))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(eq_trans Warm Word))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,Ycv bs key \/YgS en bs tx msg fence first key ->Ynu tx key \/YgS u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(YmF en u _ _ _ _ _ _ Pass K)]. }
destruct(Yhs0 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Own&_).
pose proof(YjQu en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as Upper.
exact(conj New(conj(fun X V=>Own X(Pass X V))(eq_trans(Upper a High)Word))).
Qed.
Theorem YjQw input ctxt initial k lower en r fin ev msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Yhrq en msg ->forall a,scratchStart<=w2n a ->YeK(w2n a)(globals en) ->YxS en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&Live&Sponge&From&To&SR&RR&Order&Buf&Before&After&Log&Cap)a High Cursor site s args body ls rt Visit Here Enter outcome t Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m bs pl rows n bo arr tx log builder msg fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(T:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YWj move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(YfuO input ctxt initial k en u y rv a lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
assert(Lift:forall key,Ycv bs key \/YgS en bs tx msg fence first key ->Ycv bs key \/YgS m bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(YmF en m _ _ _ _ _ _ _ K)].
intros X H;exact(YR3 en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
exact(proj2(proj2(YjQv input ctxt initial k m t v lower a bs pl rows n bo arr tx log builder msg fence first sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(now rewrite G)Before After ltac:(now rewrite G)ltac:(now rewrite G)High Witness))).
Qed.
End Qcyq.
Module Qcyr.
Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 QcwC Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX Qcwq Qcwr QcxO QT8 QcwD QaX QZg QmH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import List.
Import ListNotations.
Import Qas QaX Qab QcIe QcIg Qat Qdx QZJ Qap QN QT QbF QaH Qgk QeW QyN QJ Qad7.
Import QfF.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import QeW QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT8 QZg Qcxl Qcxj QJm Qcyl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcyn.
  End Qcyr.
Module Qcys.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Qaq Quj QbX Qap QxP QCu.
Import list.
Import Qav.
Definition YjQx(args:list(exp 64)):=match args with|[a;panLang.Const w;c;d;e;f;g;h]=>bool_decide(w=n2w 1 \/w=n2w 2)|_=>false end.
Definition YjQy(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "start_child")&&negb(YjQx args)|_=>false end.
Definition YjQz(_:mlstring):=true.
Example start_argument_table:forallb(YaD YjQy YjQz)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjR0 args:YjQx args=true ->exists a w c d e f g h,args=[a;panLang.Const w;c;d;e;f;g;h] /\(w=n2w 1 \/w=n2w 2).
Proof.
destruct args as[|a[|b more]];try discriminate;destruct b;try discriminate.
destruct more as[|c[|d[|e[|f[|g[|h[|x rest]]]]]]];try discriminate.
intro H;apply bool_decide_spec in H;eauto 12.
Qed.
Theorem YjR1 {F}(start s:state 64 F)p args b ls rt:code start=Yi ->reached QG.entry_call start p s ->YJ p(strlit "start_child")args ->QJ.entry_call s(strlit "start_child")args b ls rt ->exists kind,Ya(set_locals ls(dec_clock s))(strlit "kind")kind/\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros C At Here(vs&A&L&Tick).
pose proof(YaR YjQy YjQz start_argument_table QG.entry_call start p s C eq_refl At)as Good.
assert(Shape:YjQx args=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(YjQx args)=false)in Good;apply negb_false_iff in Good;exact Good. }
destruct(YjR0 _ Shape)as(a&w&c&d&e&f&g&h& -> &K).
cbn[extra.OPT_MMAP eval]in A;repeat match type of A with context[eval s ?x]=>destruct(eval s x)in A;[|discriminate A]end;injection A as<-.
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Yb6l in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists w;split;[reflexivity|exact K].
Qed.
End Qcys.
Module Qcyt.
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
Import QT QN QU QaZ QdH.
Import asm.
Import QoT Qa1 Qax Qam QaK QaO Qa7 QmZ.
Import QZ QkU QkO QaN Qf0.
Import alignment.
Import QtL QaA Quj Qma.
Import Qax Qc8 QkU ProtectedGlobal QdS Qre Qak.
Import QB7 Qhw QsH QaM QJ QN QU QT Qam QaK Qap Qa7 Qa1 QaO Qpo.
Import extra.
Import Qvb QB7 Qhw QsH QaM QJ QN QU QT Qam QaK Qap Qa7 Qa1 QaO Qpo Qma QZ QaA Qc8.
Import Base.
Import Parameters SourceSemantics.
Import Qma Qhw QT Qap QB7 QsH Qaf QgV QJ Qab Qdk QN QG Qak QaA Qpo Qvw QEg.
Import Qrr Qvb QaNZ QcHi Qcys QMS QcHg QaN Qc8 QaH Qt7 Qav QcT QaX QeT.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YjR2 {F}(s t:state 64 F)rec kind msg ret:Ya s(strlit "rec")rec ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaXO,s)=(Some(panSem.Return ret),t) ->Yl t rec 16=panSem.Word kind.
Proof.
intros R K M E;unfold YaXO,YaMZ in E.
unfold Ya in R,K,M.
do 2(let u:=fresh "u" in destruct(Yc4 _ _ _ _ _ _ E)as(u&Store&Tail);destruct(Ybr _ _ _ _ Store)as(L&Gl);rewrite<-L in R,K,M;clear E Store L Gl;rename Tail into E).
destruct(YaXP 16(Var Local(strlit "kind"))_ _ t ret rec kind R K E)as(v&Lv&_&Wv&_&E1).
rewrite<-Lv in R,M.
destruct(YaXP 40(Var Local(strlit "msg"))_ _ t ret rec msg R M E1)as(w&_&_&_&Ow&E2).
assert(Tag:Yl w rec 16=panSem.Word kind).
{ unfold Yl;rewrite Ow;[exact Wv|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate Eq. }
clear E E1;rename E2 into E.
do 2(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;destruct(eval _ _)as[?|]in E;[|discriminate];destruct(is_valid_value _ _ _ _)in E;[|discriminate]).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _<-;exact Tag.
Qed.
Lemma YjR3 {F}(s t:state 64 F)kind msg ret:code s=Yi ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yl t rec 16=panSem.Word kind.
Proof.
intros C K0 M0 E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&P&B& ->).
destruct(Ybd _ _ _ _ _ _ _ _ B)as(vs&pc&ls&sh&val&u&last&_&_&New&Tail& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&b&loc&shape&rv&a&final&Args&L&Alloc&Body& ->).
injection Args as<-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(YzG(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old&fp&_&Fp&Below&_& -> &_&Gl).
set(rec:=Yp9(n2w 104)old)in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya entry(strlit "kind")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K0).
assert(M:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M0).
destruct(YrT _ _ _ entry final _ Body)as(vv&pp&ll&ss&value&cleared&_&Lookup&Zero&Finish).
pose proof(Yal _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)Y0m Lookup)as ->.
pose proof(YbSd(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:YbqW final)by exact(YbqX mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:FLOOKUP(globals final)(strlit "scratch_ptr")=FLOOKUP(globals mid)(strlit "scratch_ptr")).
{ refine(globals_check_sound _ _(Yuj _ 0)YaXO _ mid final _ Cm Finish);vm_compute;reflexivity. }
exists rec;split;[change(FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord rec));rewrite Cursor,Kept;exact Ps|].
exact(YjR2 mid final rec kind msg ret R K M Finish).
Qed.
Lemma YjR4 {F} fields(caller s:state 64 F)rec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->(n2w off:word 64)<>n2w 16/\exists w,Ya s key w) ->YcF4 caller(fill_resume fields)s ->globals caller=globals s/\Yl caller rec 16=Yl s rec 16.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Keys P.
- pose proof(Yb4n Y5p YapW caller s eq_refl P)as ->;auto.
- destruct(Yb4m Y5p YapW caller s(Store(YfP(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u&Put&Tail).
destruct(Keys off key(or_introl eq_refl))as(Far&w&W).
destruct(YbT s u _(Var Local key)_ w(YdQ _ _ _ _ Rec)W Put)as(_&_&Other).
destruct(Ybr _ _ _ _ Put)as(L&G).
destruct(IH u ltac:(rewrite G;exact Rec)ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Tag].
split;[exact(eq_trans Global G)|rewrite Tag;unfold Yl;apply Other].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;exact(Far(eq_sym Eq)).
Qed.
Lemma YjR5 {F} (caller s:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->YcF4 caller YnP s ->globals caller=globals s/\Yl caller rec 16=Yl s rec 16.
Proof.
intros C Rec Keys P.
pose proof(YcF6 caller s _(YcF6 caller s _ P))as Snap.
destruct(YcF7 caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YII)Snap)as(pc&ls&rt&v&mid& (vs&Args&Look&Clock) &Run&Sh&Path).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as<- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with YcF4 _ _ ?st=>set(u:=st)in*end.
refine(YjR4 YII caller u rec Rec _ Path).
intros off key In;cbn[YII List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;(split;[intro Bad;apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad|]).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:= [declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges Yhpd child_body Qhw.Y0R/\ spine_check child_start_edges Yhpd Y5p child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YjR6(p:prog 64):=match p with Dec k _ _(Seq _(Seq(If _(Raise _ _)_)_))=>bool_decide(k=strlit "csnap")|_=>false end.
Local Definition YjR7(f:funname):=bool_decide(f=strlit "start_child").
Local Example child_origins_checked:YBi YjR6 Ymx YjR7/\ excludes_site(Yiw YjR6 Ymx)(fun _=>true)QG.entry_call=true/\ YjR6 QG.entry_call=false/\YjR6 child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjR8 {F}(start caller:state 64 F)rec:code start=Yi ->reached QG.entry_call start Qhw.Y0R caller ->FLOOKUP(globals caller)(strlit "cur_cont")=Some(ValWord rec) ->exists kind,Yl caller rec 16=panSem.Word kind/\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros Code At Cur.
destruct child_start_route_checked as(Route&Stops).
destruct(YeX _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YN _ _ Code _ _ Origin)as Ce.
destruct child_origins_checked as((D0&P0) &E0&Off0&Mk).
assert(Fields:exists cm kind,Ya en(strlit "cm")cm/\Ya en(strlit "kind")kind/\(kind=n2w 1 \/kind=n2w 2) /\Yiz en YfL).
{ destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Origin Mk)as(p&s&AtP&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YN _ _ Code _ _ AtP)as Cs.
destruct(YjR1 start s p args _ ls rt Code AtP Call Enter)as(kind&K&Two).
destruct(YdKg s args _ ls rt Cs Enter)as(_&a&b&c&d&x&f&g&h&_&Cm&Kb&_&_&Sc).
exists a,kind;exact(conj Cm(conj K(conj Two Sc))). }
destruct Fields as(cm&kind&Cm&Kind&Two&Scalars).
pose proof(YtS _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcF4 caller(Dec(strlit "csnap")One(Const(n2w 0)) (Seq Yf5 YcRi))en)in Path.
pose proof(YOt Y5p YapW caller en(strlit "csnap")One(Const(n2w 0)) (Seq Yf5 YcRi)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4m Y5p YapW caller _ Yf5 YcRi eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4m Y5p YapW caller checked YcRg _ eq_refl Rest)as(guarded&Guard&Tail).
assert(guarded=checked)by exact(YcRf _ _ _ _ _ Guard);subst guarded.
pose proof(YcF6 caller checked _ Tail)as Before.
destruct(Yb4m Y5p YapW caller checked YcRh YnP eq_refl Before)as(setup&Open&After).
assert(Cc:code checked=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Prefix);exact Ce).
assert(Keep:forall key,List.In key(strlit "cm"::strlit "kind"::YfL) ->FLOOKUP(locals checked)key=FLOOKUP(locals en)key).
{ intros key In;cbn[YfL List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals checked)?key]=>rewrite(Ybg key Yf5 eq_refl _ _ _ Prefix Logic.I)end;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(CmC:Ya checked(strlit "cm")cm)by(unfold Ya;rewrite Keep by(cbn;auto);exact Cm).
assert(KC:Ya checked(strlit "kind")kind)by(unfold Ya;rewrite Keep by(cbn;auto);exact Kind).
assert(Snap:exists w,Ya checked(strlit "csnap")w).
{ pose proof(YbG1(strlit "csnap")Yf5 eq_refl _ checked None Prefix Logic.I)as Shape.
unfold YLC in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals checked)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals checked)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
destruct(YbP _ _ checked setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
unfold Ya in CmC,KC;cbn[extra.OPT_MMAP eval]in Args;rewrite CmC,KC in Args;injection Args as<-.
pose proof(Yal _ _ _ _ _ _ _ _ _ Cc Yae7 Lookup)as ->.
assert(Ls:ls=(FEMPTY|+ (strlit "msg",ValWord cm)) |+ (strlit "kind",ValWord kind)).
{ unfold lookup_code in Lookup;rewrite Cc,Yae7 in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _;reflexivity. }
destruct(YjR3(set_locals ls(dec_clock checked))out kind cm value Cc ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)Run)as(r&Rc&Tag).
set(z:=set_locals(locals checked)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc).
assert(Sz:Yiz z(strlit "csnap"::YfL)).
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals checked)key=Some(ValWord w)).
rewrite Keep by(right;right;exact In);exact W. }
destruct(YjR5 caller z r Cz Rc Sz After)as(G&T).
rewrite G in Cur;change(FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Rc in Cur;injection Cur as<-.
exists kind;split;[rewrite T;exact Tag|exact Two].
Qed.
End Qcyt.
Module Qcyu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qad2 QT QN QU Qam QdI QcO QZ Qhw Qab.
Import lemmas.
Import SourceSemantics.
Import QT QN QU Qam QkO QbX QZ QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qhw.
Import Base.
Import Parameters.
Import panSem.
Import QiZ Qhw QT Qav QaW QcT QaH Qab Qaq QJ Qdk Qck QN QG.
Import QiX QdI QcHg Qcyt QaX QiH QvI QU Qam.
Import panLang.
Open Scope N_scope.
Local Abbreviation YfO:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6T(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb6W p||Yhpd p.
Local Example startup_origins_checked:YBi startup_body_mark Ymx startup_name/\ YBi startup_call_mark startup_tail_mark Ymx/\ excludes_site(Yiw startup_body_mark Ymx)(fun _=>true)QG.entry_call=true/\ excludes_site(Yiw startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(Ye1 invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark YfO=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhpd p=true ->p=Qhw.Y0R.
Proof.
unfold Yhpd;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6X in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v") |_=>false end.
Local Definition invokes_prologue(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match YfO with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:YBi prologue_mark Ymx prologue_name/\ excludes_site(Yiw prologue_mark Ymx)(fun _=>true)QG.entry_call=true/\ prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:Ye1 invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue YfO prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YjR9 {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start YfO entry ->exists caller,Yj entry=Yj caller/\clock entry+1<=clock caller/\ (reached QG.entry_call start Ycj caller \/reached QG.entry_call start Qhw.Y0R caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc7 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6X in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygm _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6a in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call Yqq)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qhw.Y0R in InTail.
inversion InTail;subst;exact Path.
Qed.
Theorem YjRA {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start prologue en ->exists entry,reached QG.entry_call start YfO entry/\ Yj en=Yj entry/\clock en+1<=clock entry.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Ygm _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc7 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeX _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yj s=Yj entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia.
Qed.
  Theorem YjRB {F}(start en:state 64 F)ev rec:code start=Yi ->reached QG.entry_call start prologue en ->Yre en ev rec ->exists x,reached QG.entry_call start Ycj x/\Yj en=Yj x/\clock en+2<=clock x.
Proof.
intros Code Visit Root.
destruct(YjRA start en Code Visit)as(entry&At&Same&Tick).
destruct(YjR9 start entry Code At)as(x&Same2&Tick2& [Launch|Child]).
- exists x;split;[exact Launch|split;[exact(eq_trans Same Same2)|lia]].
- exfalso.
assert(Rx:Yre x ev rec)by(change(Yre(Yj x)ev rec);rewrite<-Same2,<-Same;exact Root).
destruct Rx as(_&Cur&Zero).
destruct(YjR8 start x rec Code Child Cur)as(kind&Tag&Two).
rewrite Zero in Tag;injection Tag as Bad;destruct Two as[-> | ->];vm_compute in Bad;discriminate Bad.
Qed.
Local Lemma YjRC {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) ->r<>Some Error ->r<>Some TimeOut ->clock t+1<=clock s.
Proof.
intros E Ne Nt;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|injection E as<- _;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]in E;[|injection E as<- _;contradiction].
destruct(clock s=?0)eqn:Z in E;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B in E.
pose proof(evaluate_clock _ _ _ _ B)as Cu;change(clock u<=clock s-1)in Cu.
destruct o as[[| | | |v|tag v|e]|];try(injection E as<- <-;first[contradiction|change(clock u+1<=clock s);lia]).
destruct(_&&_)%bool in E;[|injection E as<- _;contradiction].
destruct(evaluate(q,_))as[o t']eqn:Q in E;injection E as _<-.
pose proof(evaluate_clock _ _ _ _ Q)as Ct;change(clock t'<=clock u)in Ct.
change(clock t'+1<=clock s);lia.
Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Ywq with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Ywq=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Theorem YjRD {F}(s t:state 64 F)ev msg r:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->evaluate(prologue,s)=(r,t) ->Yb6d r ->~YiP s msg ->clock t+1<=clock s.
Proof.
intros Ev Ptr E Exit Busy.
assert(Ne:r<>Some Error)by(intros ->;exact Exit).
assert(Nt:r<>Some TimeOut)by(intros ->;exact Exit).
destruct(YazM s t ev msg r Ev Ptr E Ne)as(DP&DT).
destruct(Yl s msg 136)as[flag]eqn:Flag.
assert(Nz:flag<>n2w 0)by(intros ->;apply Busy;exists(n2w 0);auto).
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
pose proof(Y0w s ev msg Ev DP Ptr)as Read;unfold Ybc,YfP in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq Ywq Yly,YFh s msg)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
set(st:=YFh s msg)in*.
destruct(evaluate(Seq Ywq Yly,st))as[o u]eqn:Main;injection E as -> <-.
change(clock u+1<=clock s);change(clock s)with(clock st).
pose proof(YOd st _ _ flag(Ybj st(strlit "msg")msg(n2w 136)eq_refl)DT Flag)as Rf.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Rf;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite evaluate_eqn in Main;cbn[evaluate_body]in Main;rewrite fix_clock_evaluate in Main.
destruct(evaluate(Ywq,st))as[o1 u1]eqn:Pre.
assert(First:o1<>Some Error ->o1<>Some TimeOut ->clock u1+1<=clock st).
{ intros Ne1 Nt1;rewrite prologue_prefix_shape,evaluate_eqn in Pre;cbn[evaluate_body]in Pre;rewrite G in Pre.
change(evaluate(guarded_transfer,st)=(o1,u1))in Pre.
unfold guarded_transfer in Pre;cbn[Ywq prologue Yh guestFn_frame_prologue body]in Pre.
rewrite evaluate_eqn in Pre;cbn[evaluate_body]in Pre.
destruct(eval _ _)as[v|]in Pre;[|injection Pre as<- _;contradiction].
destruct(bool_decide _)in Pre;[|injection Pre as<- _;contradiction].
lazymatch type of Pre with context[evaluate(?p,?st1)]=>destruct(evaluate(p,st1))as[o2 u2]eqn:B in Pre end.
injection Pre as -> <-.
exact(YjRC _ _ _ _ _ _ _ _ B Ne1 Nt1). }
destruct o1 as[o1|].
- injection Main as<- <-;exact(First Ne Nt).
- pose proof(First ltac:(discriminate)ltac:(discriminate))as A.
pose proof(evaluate_clock _ _ _ _ Main);lia.
Qed.
  Theorem YjRE {F}(start en fin:state 64 F)r ev rec msg:code start=Yi ->reached QG.entry_call start prologue en ->Yre en ev rec ->Yl en ev 112=panSem.Word msg ->evaluate(prologue,en)=(r,fin) ->Yb6d r ->~YiP en msg ->exists x,reached QG.entry_call start Ycj x/\Yj en=Yj x/\clock fin+3<=clock x.
Proof.
intros Code Visit Root Ptr Run Exit Busy.
destruct(YjRB start en ev rec Code Visit Root)as(x&Launch&Same&Tick).
pose proof(YjRD en fin ev msg r(proj1 Root)Ptr Run Exit Busy).
exists x;split;[exact Launch|split;[exact Same|lia]].
Qed.
End Qcyu.
Module Qcyv.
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
Definition message_offsets:=[16;24;32;152;160].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yjm:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=YqH s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->16<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. Qed.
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
End Qcyv.
Module Qcyw.
  Import lemmas.
Import QGS QY1 QOt QSR QaE Qcyv.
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
End Qcyw.
Module Qcyx.
  Import QaE QXH Qcji QY1 QnT Qcyv Qcyw QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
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
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C Ptr Top Al Span Count Keys Dom Byte Keep L.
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
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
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
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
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
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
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
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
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
End Qcyx.
Module Qcyy.
  Import Qcji QY1 QaE Qcyv Qcyw.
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
End Qcyy.
Module Qcyz.
  Import alignment.
Import QZy Qcjn Qcji QSR QbKx QcH Qio Qcyv Qcyw QXH QYy.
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
End Qcyz.
Module Qcz0.
  Import Qcji QY1 Qcyw Qcjo Qcyv Qcyz QbL2 QFM Qcu QaG Qw3 QRx QRj QXH Qig QLH Qaca QbL1 QYy Qaq.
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
End Qcz0.
Module Qcz1.
  Import Qcji QY1 QnT QaE Qcyv Qcyw.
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
End Qcz1.
Module Qcz2.
  Import QcbK Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcjr Qcjs Qcyv Qcyw Qcyx Qcyy Qcyz Qcz0 Qcz1 QYy QZy QhA QcbE QcbF QaD Qas QUS Q0q Qgk QcK QXH Qaq QGS QfO Qht QJ QVV QJm Qx9 Qcb8.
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
End Qcz2.
Module Qcz3.
  Import Qcjh QY1 Qcji Qcjt QaE Qcyv Qcyw Qcz2 Qcju Qcjw QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Qm6 QbL0 QcbK QEs QYy QLH QZy QhA QcbE QcbF Qas QUS Q0q Qgk QcK QXH Qak QGS QJ Ql4 QVV QJm Qx9 Qcb8.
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
End Qcz3.
Module Qcz4.
  Import QOt QSR QY1 Qcjy QaE QnT Qaz Qcyv Qck8 Q9N QcDy Qca QbK Qf5 Qdb Qck5.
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
End Qcz4.
Module Qcz5.
  Import Qck9 Q5l Qa4 QnT QSR Qaz Qcyv Qcz4 Qck8 Qck4 Qat Qah QQ QcK Qap QN QT.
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
End Qcz5.
Module Qcz6.
  Import QckG Qcjn QOt QSR QbZ Qcji QcbA Qcyv Qcyw Qck8 Q9N Qck4 Qck5 QckE.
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
End Qcz6.
Module Qcz7.
  Import Qck9 Q5l QY1 QckI Qaz Qcjy Qcyv Qcz4 QU Qb5 Qck5 Q9N Qck4 Qat QQ Qad QcK Qap QN QT.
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
End Qcz7.
Module Qcz8.
  Import Qck9 Q5l QY1 Qaz Qcjy Qcyv Qcz4 QU Qb5 Qck5 Q9N Qck4 Qat QQ QcK Qap QN QT.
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
Import QckO QckP QkM Qby Qcyv Qcz7.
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
End Qcz8.
Module Qcz9.
  Import QaT Qck9 Q5l QY1 Qio Qcjy QckM Qa0 Qcz4.
Import QbK1 SiteTracker QaV Qb3.
Import QckQ QckU QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ Qcyv Qcz8 QU Qck5 Q9N Qck4 Qw2 Qat QQ QcK Qap QN QT.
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
Import QckO QckP Qby Qcyv Qcz7.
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
End Qcz9.
Module QczA.
  Import Qck9 QckM Qcjy QJs QJX Qcyv Qcz4 Q9N QckW QckX QPC Q2G Q7P QFq Q3u QckT Qdv QbM2 QckS QcDi QiN Qck4 Qck5.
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
End QczA.
Module QczB.
  Import Qck9 QY1 Qcjy Qcyv Qcz4 Qck8 Q9N QcDy QZM Qby QckZ Qck5.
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
End QczB.
Module QczC.
  Import Qckb Qck9 Qa4 QnT Qag Qcyv Qcz4 Qck8 Q9N QU QZ.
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
End QczC.
Module QczD.
  Import Qck9 QckB Qcjn Qcjy Qio QaT Qcyv Qcz4 Qcz5 Qck8 Q9N Qck4 Qck5 Qb3 QU Qaq Qckf QbJf Qek QaR Qat Qah QQ QcK Qap QN Qaj QT.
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
End QczD.
Module QczE.
  Import Q5l QY1 QOt QSR QaE QnT QhW Qcyv Qck8 Q9N QcE2 QcE0 Qck4 Qck5 QQZ Q7D Qa4 Qah QfF Qaj.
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
Import Qck7 Q7q QRj QKD QVk Qck9 Qcyv Qcz4.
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
End QczE.
Module QczF.
  Import QSR QY1 Qcjy Qaz.
Import Q5l Qcyv Qck8 Q9N QcEe QcER Qck4 Qw2 Qck5 Qag Qaq.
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
Import QGS QJm Qcb9 Qa9 Qap QUS Q2H QDI Qaq Qbo Qc7 QcbF Qck7 Qck9 QcDV QKD QVk QZM Q7D QyN Qcyv Qcz4.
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
End QczF.
Module QczG.
  Import Q5l QY1 QOt QSR QaE Qcyv Qck8 Q9N QcDy Qckk Qck4 Qck5.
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
End QczG.
Module QczH.
  Import Qck9 QY1 Qcjy QnT Qcyv Qcz4 Qck8 Q9N QcDy QZM Qck6 QZ.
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
End QczH.
Module QczI.
  Import QaE Qcjx QckB Qcjy Qcji Qcyw Qcz3 Qcz5 Qio QckH Qcz6 Qck1 Qck8 QckV Q9N Qcz9 QckY Qdv QczA QdF Qcka QcDo QczB Qck4 Qck2 Qckc Qaw QczC QcDt Qck5 Qckd Qca QkM QcDJ Q9s Qckh QczD QckG Qag Qa6 Qcvc QDI QczE.
Import Qck9 Qckj Qbz QKM QaD Qas Qcyv Qcz4 QczF QAD Qgn Qckf.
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
Import Qckl Qck7 Qckm Qcyv QczG Qcju Qcvd QQZ QXd QQs QbJ6 QyN Qcq Qmv Qbo Qab.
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
Import Qcyv QczH.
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
End QczI.
Module QczJ.
  Import Qcji Q5l Qcjq Q4C Qw2 Qio Qcyv Qcyw Qcz1 QAD Qaq.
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
End QczJ.
Module QczK.
  Import Qcji Q5l QnT Qcjq Q4C Qw2 QhW Qio Qcyv Qcyw Qcz1 QAD QfF Qaj.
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
End QczK.
Module QczL.
  Import Q4D Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcvh Qcvi QaE Qcyv Qcyw Qcyx Qcyy Qcyz Qcz0 Qcz1 QczJ QczK.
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
Import Qcyv Qcz2.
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
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Qcz2.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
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
End QczL.
Module QczM.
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
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg Qcyv QczI.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd Qay Qao QSR Q5T QOt Qcyv Qcyw Qcz3 QczI QczL.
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
End QczM.
Module QczN.
Import Qceg Qced QcdM Qcjx Qbz Qcjt Qh5 Qcji Qcjy QJ Qaj QfF Qcjz Qbr4 QchB QfL QTI Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qcks Qckm Qaz QEs QLH Qcjw QGS Qt5 QTr QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ QfF Qgk Qa5 QaH Qavj QkY QkS QaR Qk3 QaD Qb3 Qas QhN Qae QZ Qac Qby QfA Qad Qai Qah QT QN QU QaT Qat Qm6 QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QAm Qcje Qag Qo3 Qav.
Local Opaque evaluate Yi guestAst.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP QTr QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QU9.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QkM QaD QaR Qdw Qb3 Qas Qt5 Qk3 QfA QaQ Qby Qae QJ Qaz QZ Qh5 QaH QhN Qbz Qah Qa5 QQ Qac Qad QkS Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 QcbJ Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP QTr QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QU9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 Qk3 QUd QaX QaM QQ Qg6 QqE QbB QyH QJ Qab Qdw QaR QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m.
Open Scope N_scope.
Import QaD QacM Qbv QzZ Qm6 Qby Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnL Qaj QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QBz Qgk QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ QMq Qa4 Qac Qavj.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QgE QbX QaM Qaj Qa5 Qd7 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import QG QQ Qaj.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ.
Import alignment.
Import Qof QfF Qgk Qm6.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import Qm6.
Import QBz Qbv Q59.
Import Q5r Qby QaD Qaz QN QT QJ Qag QbB QU QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ QaI Qb8 Qab Qat QMq Qd7 Qof Q7e QfF Qgk Qa4 Qas QgE QqE QyH Qvl Qb2 Q9x.
Import ffi.
Import QbB.
Import QY Qbw QaX Qae Qad Qah QaT QZ.
Import Qb8 Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qas.
Import Qav QaH QiB QgE QbX QaM Qaj Qa5 Qd7 QN QT QJ QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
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
Import QU QgE.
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
Import Qai QZ Qof Qgk Qm6.
Import QBz Qbv Q59.
Import Qd7 Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qdw Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab QZ Qh5 Qas Qac Qa5 Qaz QN QT QhN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd7 Qg6 QaX QRK QkY QJ.
Open Scope N_scope.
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
Import Qb8 QT Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaD QaH Qaz Qai.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ QhI QaI QbY Qb8 Qab Qat QfS Qa9 Qau QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QyH QUk Qvl Qb2 Q9x QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QZ QQf QMq Qbw Qav Qbk Qau Qat Qo3 Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz Qd7 QaI QNI Qb1F QaD QZ Qm6 Qbk QQ QaH Qgk Qof Qac QJ Qab Qaj Qdw QfF QY QN Qae Qby.
Import Base.
Import Qas QZ Qm6 Qbk QaM Qgk Qof QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qah QQ QaH Qac Qai QJ Qab Qdw QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import Qdw QZg Qcoi QNI QdO Qb5 QlO QkP.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qcp Q0O QnZ Qb3 Qcfk Qcd4 Qcd1 Qcd2 Qcd3 QnJ Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz Qbz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qa5 Qbb Qbk Qb2 QIZ Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE.
Import Qaj.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG Qb8 QaH QT QU Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee Qbv QR7.
Import Qad Qae QaR Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qd7 Qbw QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL Qah QfF Qof Qvl QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Qb2 Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QnT Qas Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM QtL QDq.
Import Qdw ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 QaP Qab QU QaD.
Import Qap FrameIterationWork Qaj.
Import QY QeG Q8o Qag Qcs Qjc QcG QkS QaR Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import Qdw.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QER QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM Qa5 QhI QbY Qb8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QgE Qg6 QyH Qvl QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 Qb2 QbB QME Qbz QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QaR QEH Qau.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk Qae QbRy Qac Qd7 Qbw Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ Qbb QCJ Qcs QzL Qbv QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI Qaz QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh QZ Qab Qac QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qb8 QZ Qgr Qsm QaM QnE Qgs QoX Qae QmN QcIP Qbb QS7 QkV Qa5 Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas Qb2 QU Qdv FrameIterationWork Qa3 QaP QQ QaH Qai Qaj Qqt QhK Qn6 QqK Qi4 QcG QaR QN QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp Qyo QfI QcG QkP Q7Y QWZ QaH Qb8.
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
Import Qc3z QSB Qb8 QbY QT Qag QU QJc QqO QuY Qah QaI QcII QQ Qac Qai QJ QnE Qab QXX QY QN QG Qaz Qbz QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5 Qa5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 Qaj QXB QUI QaM Qdc QbB ProtectedGlobal Qbw QaX Qa5 QhI Qb8 QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qbz Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QhN QaQ QT Qag QU QQ QJ QN QED Qat Qau QiN QZ Qas QG QY Qae Qai QaT Qav Qad Qo3 QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P Q9C Qhv QSB Qvy QnE QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qvy Qh5.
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
Import Qah QcIQ QQ Qai QJ Qa5 QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import Parameters.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ QhI QaI QbY Qb8 Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QyH QUk Qvl Qb2 Q9x QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qbw Qav Qbk Qau Qat Qo3 Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qd7 Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QaI QNI Qb1F.
Local Opaque Yi guestAst.
Import Qb5 QlT Qdw QER QZ6 Qxd QcbJ Qcp QAD Q4D QcvR Qcoh QTI QcIQ QkV QIr.
Open Scope N_scope.
Import QT8 QnJ Qb2 Q59.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9N Qcwp Qcwq.
  Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjRF input ctxt s0 k cut sc els w lw o ls rt child(t:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YjMj start sc cut ->Y4r sc ->Yav sc ->YIu sc ->reached QG.entry_call start YcT sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybk els One ->let e:=set_locals els(dec_clock sc)in let en:=set_locals lw(dec_clock w)in follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Ya w(strlit "msg")msg ->reached(Ysd(strlit "process_message"))w Ycq en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Ycq en YaA p ->cut+1+1<=clock p -> (forall m,Ya sc(strlit "m")m ->YbF sc m) ->exists bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,Yn sc packet/\ ordinary_open_state start(cut+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child/\ (YbF p msg/\Ybi p child msg) /\ (exists b,reached QG.entry_call start YaM b/\cut+1<=clock b/\Ya b(strlit "pl")pl) /\ FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals p)(strlit "bal_accounts")=Some(ValWord dir) /\later_words sc p.
Proof.
intros D start U P Facts Reserve SiteLinks FeeSite Rsc Enter e en Route Mw WP Men Ro MO Mo Ent Run p EP Time Ordered0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybk e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))as Rw.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Ren.
pose proof(Yas _ _ _ _ EP)as Tpe.
pose proof(Yas _ _ _ _ WP)as Tw.
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Route))as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yas _ _ _ _ Path0).
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
destruct(Ymg input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YxD input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YE bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(Yhqh sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:Yhqf sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2I input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqz base key).
assert(Full:YaV sc bs tx msg0 fence first owns0)by exact(Yiqy sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(YeqZ e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYm _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(YibF start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeV tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YDj sc e tx log eq_refl OwnJ)). }
  pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Steps1&Steps2).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YTc e mid r msg0 ptr Ce NamedE Region Cell Steps1)as(Er&Mmid&CellMid&_);subst r.
pose proof(YedU _ _ _ Steps2)as Ew;subst w.
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
pose proof(YjMk mid mid msg ptr Mmid CellMid Steps2)as NZ.
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YN5 e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YCm key0(Reflected key0 In)e mid Yd9 packet fp sp Ce Arena Ordered Steps1). }
pose proof(YdD _ _ _ _ _ Steps1)as VisitMid.
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbH _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YCm key0(Yihw key0 H)e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(YenC e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihX start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
assert(EnFrame:Yj en=Yj mid)by reflexivity.
pose proof(allocation_heap_frame e mid en packet stop Heap EnFrame)as HeapEn.
pose proof(YgR mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)as InitEn.
pose proof(creation_cache_frame mid en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)as ColdEn.
pose proof(process_exit_frame start mid en bs arr tx msg fence first packet EnFrame Placed)as PlacedEn.
assert(KeysEn:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key0=FLOOKUP(globals e)key0)by exact Keys.
  assert(MsgLow:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Bound;lia).
assert(Tt:cut<=clock t)by(change(cut+1+1<=clock t)in Time;lia).
destruct(Y3K input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt)as(Captured&Lay).
destruct(YRZ input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y8c ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbU key0 _(YbM key0 10)Yf3 Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
pose proof(table_heap_after _ _ _ _ HeapEn)as HpStop.
assert(HF:table_heap_frame en p stop stop).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbH _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Bound;lia. }
set(owns:=Yai owns0 packet stop)in*.
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:Y7 p bs tx msg fence first owns/\ YnC p bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)).
{ refine(YhJ en p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stop stop Mn InitEn PacketOwned Room HF _ _);apply OpenKeys;cbn;tauto. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mn)open_process_keeps_cache_pointer EP))as WsAfter.
destruct(packet_cache_open start en p stop stop bs pl rows n bo arr tx log buf msg fence first packet HF WsAfter ColdEn PlacedEn)as(ColdP&Current).
assert(Handles:YdH p child msg).
{ pose proof(Yfnl en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs). }
assert(Linked:Ybi p child msg).
{ pose proof(Yfnl en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDd input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs)as((tb&_&H168&H152) &L176&_&_).
split;[|exact L176].
change(theWord(Yl t child 168)=theWord(Yl t msg 152));now rewrite H168,H152. }
assert(Origin:wrapper_packet_origin start(cut+1)YaA p msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP)))))))). }
assert(NamesP:forall q z,reached YaA p q z ->YbC z log).
{ intros q z R.
exact(Yl8 Ybk e _ z log Ce ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP(reached_trans _ _ _ _ _ _ EP R)))(proj1 Journal)). }
assert(FieldsP:transfer_fields p msg tx fence child owns).
{ refine(Yihp e en p bs pl rows n bo arr tx log buf msg fence first packet stop stop child key ptr owns(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cold Storage0 SendCell(proj1 Reg) (or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)PtrLow PtrEnd _ HeapEn(proj1 InitEn)HF Link).
intros b0 len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names2:forall k0,List.In k0[strlit "bal_accounts";Yag false] ->FLOOKUP(globals p)k0=FLOOKUP(globals en)k0).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame sc en packet stop)by(destruct HeapEn;constructor;assumption).
destruct(Yfo6 sc en p bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop stop owns Seed Warm SiteFrame HF(fun name I=>KeysEn name(or_intror(or_intror I)))Names2(proj1 After) (or_intror(conj eq_refl eq_refl)))as(Scan0&_).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YE bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
assert(Recipient:Ytl sc msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Target(proj1 Dest NZ))))).
pose proof(YeoK sc en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(YeoK en p msg bs stop stop InEn HF ltac:(lia))as InP.
pose proof(Yfo7 sc msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfo8 sc en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfo8 en p msg stop stop EntryHead HF)as HeadP.
assert(StorageP:YqH p tx fence).
{ refine(Yitr e en p bs tx fence packet stop stop Cold Storage0 _ HeapEn HF).
pose proof Full as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ SiteFrame))as E0;injection E0 as ->;lia. }
assert(FeeP:YeV tx log p).
{ destruct Owned as(world&item&_&_&_&_&G).
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals sc)(strlit "journal_n"))by exact(GKeep _(or_introl eq_refl)).
pose proof(Yitx sc en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count(conj(Ycc e sc eq_refl(proj1 FeeStart))(YDj e sc tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yitx en p bs tx log msg fence first stop stop owns(proj1 InitEn)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y8c;cbn;tauto. }
assert(RowsP:Ydl p tx)by exact(Yity e en p bs tx msg fence first packet stop stop owns0 Full Cold HeapEn HF).
exists bo,arr,pl,rows,n,bs,ws,key,tx,log,buf,dir,floor,fence,first,packet,stop.
split;[exact(table_heap_before _ _ _ _ SiteFrame)|].
split;[|split;[|split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split]]]].
3:{ destruct(proj2(proj1 Scan0))as(h2&ps2&rs2&zs2&os2&fs2&ix2&_&Dir2&_);exact(proj1(proj2 Dir2)). }
3:{ split;[|split;[|split]].
- exists packet,stop;split;[exact(table_heap_before _ _ _ _ SiteFrame)|split;[exact(table_heap_after _ _ _ _ HF)|split;[exact(table_heap_aligned _ _ _ _ HF)|split;[exact Bound|]]]].
intros a _ La;rewrite(table_older_words _ _ _ _ HF a ltac:(lia));exact(table_older_words _ _ _ _ SiteFrame a La).
- exact(eq_trans(table_memory_domain _ _ _ _ HF)(table_memory_domain _ _ _ _ SiteFrame)).
- exact(eq_trans(table_byte_order _ _ _ _ HF)(table_byte_order _ _ _ _ SiteFrame)).
- intros g[<-|[<-|[<-|[]]]];(eapply eq_trans;[first[exact WsAfter|apply Names2;cbn;tauto]|]).
+exact(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)).
+exact(KeysEn(strlit "bal_accounts")ltac:(cbn;tauto)).
+exact(KeysEn(Yag false)ltac:(cbn;tauto)). }
2:{ split.
- refine(Ysb en p msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Ysb sc en msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Ordered0 msg Named))).
+intros a I;apply(table_older_words _ _ _ _ HF);unfold YD in I;lia.
+intros a I;apply(table_older_words _ _ _ _ SiteFrame);unfold YD in I;lia.
- exact Linked. }
split.
{ pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom).
change(w2n Yy)with scratchStart in Bound.
exact(conj Digit(conj Nib(conj SpPl(conj PlBs(conj KeyBo(conj H(conj H0(conj H1(conj(proj2 Journal)(conj BSKey(conj KeyLog(conj Room(conj Span(proj2 Bound)))))))))))))). }
split;[exact Origin|split;[exact NamesP|split]].
{ refine(conj Lay(conj Link(conj Handles(conj _ _))));unfold p,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Mo|reflexivity]. }
split;[exact(conj After(conj ColdP Current))|split;[exact FieldsP|split;[exact Scan0|]]].
exact(conj(conj InP HeadP)(conj RowsP(conj StorageP FeeP))).
Qed.
End QczN.
Module QczO.
Import QYy QZy QhA Q6w Q4C QaD Qas Qaz QUS Q0q Qgk Qaa QcK QXH QGS QJ QVV QJm Qx9 QSb Qdv Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qah QQ QaH Qgk QAi Qai QJ Qab Qaj QQt QcG QkY QfF QY QaR QN QG Qby Qcp QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qcvf Q4D QSb QaO Qx9 Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 Qaf QcwC Qcvg Qib.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR Qa2 Qlp.
Import Qat QYX Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD Qg6 QaX Qa5 QZg QmH Qhv QkV Qbw QaI QRe.
Import ffi.
Import List.
Import QcIQ Qcp Qas QaX Qg6 Qab Qck Qa5 QcIe QcIg Qau Qat QcIp Qdx QZJ Qap QaO QZ Qaf QQ QG QN QT Qah QY QaI Qai QbF QaH Qgk QyN QJ Qaa Qad7 Qaj QfF Qib QcJC.
Import Parameters SourceSemantics.
Import QN QG QkV QQ Qah Qai QT8 QZg Qhv QTe QJm Qdv QeK QaNl Qcyn Qcyl Qcxp Qcvf Qcwq Qcxq Qcxl Qcxj QcJC QcIp QcIQ.
Import QmG QTe QeK QaD QlS Qaz QaO QZM Qcp Qdv Qaj Qib Qck QcvR QT8 QczN QRe QaNl Qbw Qah.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma prepared_address_rows(s:S)bs pl rows n bo arr tx log buf msg fence first src dst(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Yav s ->w2n(YE bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yl s msg 16=panSem.Word src ->Yl s msg 32=panSem.Word dst -> (Ycv bs src \/YgS s bs tx msg fence first src) -> (Ycv bs dst \/YgS s bs tx msg fence first dst) ->Yhrr s msg.
Proof.
intros R Sub Links KeyTx J From To Src Dst.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA s bs tx msg fence first _ owns R Sub)Links KeyTx)as Ix.
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),fence,first,src,dst.
exact(conj(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows)))(conj J(conj From(conj To(conj Src Dst))))).
Qed.
  Lemma launch_journal(s z x:S)log:YbC x log ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(J&_)Store Same;destruct(Ybr _ _ _ _ Store)as(_&G).
rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact J.
Qed.
  Theorem YjRG input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock x ->QZg.Y9N start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->Yhrr s msg.
Proof.
intros D start U P Systems Txs Res TimeX Launch s Prep Ts.
destruct(created_launch_links input ctxt s0 k lower x p msg D U P Systems Txs Res TimeX Launch)as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&Rsc&TimeP&ToP&Entry&Inc&Open&_&Msgs&_&_&Words&Mc).
pose proof(Y9M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct Launch as(s1&z&o&ls&rt&ch&t&w&lw&Rp&Prep1&_&Store&Same&_&_&_&_&_&_&_&_&_&_&_&PX&_).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
destruct Orders as(O1&O2&O3&O4&O5&O6&O7&O8&O9&_).
destruct(YjNp input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s child D U P O1 O2 O3 O4 O5 O6 O7 O8 O9 Rp Open Prep ltac:(lia))as(((R&_) &_& ((Links&_) &_) &_) &_&Cells&_).
destruct R as(R&_).
destruct Entry as(_&_&_&_& (_&_&_&ArrTx&_) &_&_&_&Room&_&_&_&_&_&_&_&_&_&_&_&_&KeyArr&_).
pose proof Open as(_&Names&_&_& (_&_& (src&FromCell&SrcQ) &dst&ToCell&DstQ) & (_&_&_&Place) &_).
pose proof(launch_journal s z x log(Names Ycj x PX)Store Same)as Jn.
pose proof(Yas _ _ _ _ ToP)as Tsc.
pose proof(YhrN input ctxt s0 k lower D U P Res)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(At16:YD msg 176(msg+n2w 16)%w)by(unfold YD;rewrite Yq by lia;lia).
assert(FromSc:Yl sc msg 16=panSem.Word src).
{ unfold Yl in FromCell|-*;rewrite<-(Words _ At16),<-(Msgs _ At16);exact FromCell. }
pose proof(proj1(Sender sc Rsc ltac:(lia))msg src Mc FromSc)as SrcAl.
destruct(Place dst ToCell)as(DstAl&_).
assert(KeyTx:w2n(YE bs)+59<=w2n tx).
{ lia. }
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src dst wide R _ Links KeyTx _ _ _ _ _).
- intros b len O;apply O4;left;exact O.
- exact Jn.
- rewrite(Cells 16 ltac:(lia));exact FromCell.
- rewrite(Cells 32 ltac:(lia));exact ToCell.
- right;exact(YhsG s bs tx msg fence first src wide SrcAl SrcQ R).
- right;exact(YhsG s bs tx msg fence first dst wide DstAl DstQ R).
Qed.
  Theorem YjRH input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock x ->QZg.YapQ start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->Yhrr s msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch s Prep Ts.
destruct Launch as(s1&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep1&_&Store&Same&_&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YjQq sc els _ m(YN _ _(proj1 M)_ _ Rc)Mc Enter)as Me.
assert(CE:reached YcT sc YhO e).
{ assert(Shape:exists key sh q,YcT=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
assert(m=msg).
{ pose proof(YcTH _ _ _ _(strlit "msg")_ w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc CE))Route)as L.
pose proof(eq_trans(eq_sym(Mw:FLOOKUP(locals w)(strlit "msg")=_))(eq_trans L Me))as E;injection E as E;exact(eq_sym E). }
subst m.
assert(ToP:reached YcT sc YaA p)by exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP))).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(Yas _ _ _ _ ToP)as Tsc.
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YR0 input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjRF input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&HeapSc&OpenS&_&_&_&_&Later).
rewrite<-Ep in OpenS,Later.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp OpenS Prep ltac:(lia))as(((R&_) &_) &_&_).
destruct(@QczM.ordinary_preparation_journal(fun i c=>c=Yl p msg i)input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp OpenS(fun i _=>eq_refl)Prep ltac:(lia))as((LinksS&Owner) &_&Kept).
pose proof OpenS as((_&_&Sponge&PlBs&_&KeyArr&ArrBuf&BufTx&_&BsKey&_&Room&Stop&StopHi) &_&Names&_& ((Rq&_) &_) & (_&_& (src&FromCell&SrcQ) &_) &_& ((ptr&_&PtrBs&_&ToCell) &_) &_).
pose proof(launch_journal s z x log(Names Ycj x PX)Store Same)as Jn.
pose proof Rq as(hq&_&_&_&_&_&_&BsTx&TxF&FMsg&_).
pose proof(YhrN input ctxt s0 k lower D U P Rest)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(FromSc:Yl sc msg 16=panSem.Word src).
{ destruct Later as((hp&top&Hp&_&_&_&Low) &_).
pose proof(Yne _ _ _ Hp HeapSc)as E;subst hp.
unfold Yl in FromCell|-*;rewrite<-Low;[exact FromCell| |];rewrite Yq by lia;lia. }
pose proof(proj1(Sender sc Rc ltac:(lia))msg src Mc FromSc)as SrcAl.
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src ptr _ R _ LinksS ltac:(lia)_ _ _ _ _).
- intros b len O;left;left;left;exact O.
- exact Jn.
- rewrite(Kept 16 ltac:(cbn;auto));exact FromCell.
- rewrite(Kept 32 ltac:(cbn;auto));exact ToCell.
- right;exact(YhsG s bs tx msg fence first src _ SrcAl SrcQ R).
- left;left;lia.
Qed.
End QczO.
Module QczP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qap Qna QJ Qab QN Qil QiK QeW QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Qab QeW Q17 Q0u QcK QyN QHK Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW QkV Qcyn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcyr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QcJ QzJ.
Local Opaque evaluate guestAst Yi.
Lemma YjRI start low high:low+1<=high ->Yhq start(low+1) ->Yhq start high.
Proof.
intros Le;replace high with(low+N.of_nat(N.to_nat(high-(low+1)))+1)by lia.
generalize(N.to_nat(high-(low+1)));clear high Le;intros m Base;induction m as[|m IH].
- replace(low+N.of_nat 0)with low by lia;exact Base.
- replace(low+N.of_nat(S m))with(low+N.of_nat m+1)by lia;exact(YjN0 start(low+N.of_nat m)IH).
Qed.
    End QczP.
Module QczQ.
Import QhQ.
  Import QYy QZy QhA Q6w Q4C Qas QUS Q0q Qgk Qaa QcK QXH QGS QJ QVV QJm Qx9 QSb Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk QaG Qah QQ QaH Qgk QAi Qai Qij QJ Qab Qaj QQt QcG QkY QfF QN QG Qby Qbb QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w QdI Q0G Qap.
Import alignment.
Import Qcvf Q4D QSb QaO Qam QaK Qx9 QOt Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0 Qaf QcwC Qcvg Qib QeW.
Import QcwF QcwG Qi4 QcQ0 QfI QcU1 QLN QSR Qa2 Qlp.
Import Qat QYX Qcwq Qcwr QcxO QT8 QcwD QaX QZg QTY QmH Qhv QkV.
Import ffi.
Import List.
Import Qas QaX QdI Qab Qck QvI QcIe QcIg QiX Qat QcIp QcJ7 Qbb Qbk Qdx QZJ Qap QaK QaO Qam QZ QU Qaf QQ QG QN QT QaG Qah Qai QbF QaH Qgk QeW QyN QJ Qaa Qad7 Qaj QgE QBz QcJ6 QfF Qib.
Import Parameters SourceSemantics.
Import QkV QTY Qcpj QcyU QT8 QZg Qcxl Qcxj Qhv QJm Qij QcIp Qcyl Qcym Qcyn QZ QT Qap Qam Qai QdI Qna Qaf QJ Qab Qck QvI QN QG QiH Qil QiK QeW QQ Qah QiX QmD QjF.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbF Qai Qaf QJ QN QG QZ Qap QaG QdI QjF QcK Qaj.
Import Parameters.
Import extra.
Import Qab Qbk QvI QiH Q17 Q3W Qaa Q0u QcK QyN QHK QaG Qa7 Qcyq QcIp QeW QkV Qcyn Qcyr Qcyu Quf QcJ QzJ Qhv QczO QczP.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YjRJ(start s z x p en:state 64 HostMemory.HostMemory)ev rec msg:mapped start ->reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yhrr s msg ->Yhrr en msg.
Proof.
intros M Rp Prep Store Same(w0&V)Ren Eq Root Floor Gap Rows.
destruct(evaluate_invariants _ _ _ _ Prep)as(Ds&_&Bs&_).
destruct(Ybr _ _ _ _ Store)as(_&G).
assert(CurZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-G;exact(proj1(proj2 Root))).
destruct(YbT z x _ _ _ _(YdQ z _ rec 24 CurZ) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
refine(YhsF s en msg _ _ _ _ Rows).
- change(globals(Yj en)=globals s);rewrite Eq;exact(eq_trans G(f_equal snd Same)).
- now rewrite Ds,(Qbb.YbH _ _ _ _ Ren),(Qbb.YbH _ _ _ _ Rp).
- now rewrite Bs,(Qbk.reached_byte_order _ _ _ _ Ren),(Qbk.reached_byte_order _ _ _ _ Rp).
- intros a Bound;change(memory(Yj en)a=memory s a);rewrite Eq;change(memory x a=memory s a).
rewrite Keep;[now rewrite(f_equal fst Same:memory z=memory s)|].
intro E;subst a.
rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YjRK input ctxt s0 k lower(x en:state 64 HostMemory.HostMemory)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->lower+1+1<=clock x ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl en ev 112=Word msg ->~YiP en msg ->Yhrr en msg.
Proof.
intros D start U P Systems Txs Res Setters Au Tx Rx Ren Eq Root Fr Floor Gap Ptr Busy.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(AllReady:forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower+1<=clock sys ->system_entry_ready start sys).
{ intros sys Rs Ts.
destruct(Yj6d input ctxt s0 k sys(lower+1)D U P Rs Ts)as(b&f&B&F&_&Ready& [E|Later]).
- subst f;exact Ready.
- exact(proj1(YjQV input ctxt s0 k lower D U P Systems Txs sys b f Rs Ts B F Later)). }
destruct(YjQo input ctxt s0 k(lower+1)x D U P Rx ltac:(lia)AllReady)as(p&m&Cases).
assert(Mem:forall a,memory en a=memory x a)by(intros a;change(memory(Yj en)a=memory(Yj x)a);now rewrite Eq).
assert(Name:forall s o ls rt child t,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrm,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->msg=m).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
assert(T:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(YhsE input ctxt s0 k o ls rt t child lower D U P Ro Ent Open T m Mo)as(_&_&Act&_).
assert(E:child=ev).
{ destruct Snap as(z&Store&Same&_);destruct(Ybr _ _ _ _ Store)as(_&G).
pose proof(YMm p s(YN _ _(proj1 M)_ _ Rp)Prep(strlit "ev")(or_introl eq_refl))as K.
assert(Px:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child)).
{ rewrite G,(f_equal snd Same:globals z=globals s),K,Ep;exact Act. }
pose proof(eq_trans(eq_sym Px)(proj1 Root))as E;now injection E. }
subst child.
pose proof(YjQp input ctxt s0 k(lower+1)x p s o ev t m ls rt rec D U P Setters Au ltac:(lia)Rp Prep Ts Ro Mo Ep Ent Open Snap Fr Gap(proj1(proj2 Root)))as Cell.
unfold Yl in Ptr,Cell;rewrite Mem,Cell in Ptr;now injection Ptr. }
assert(OpenCase:forall s o ls rt child t,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrm,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->Yhrr s m ->Yhrr en msg).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap Rows.
destruct Snap as(z&Store&Same&Sv).
pose proof(YjRJ(set_clock k s0)s z x p en ev rec m M Rp Prep Store Same Sv Ren Eq Root Floor Gap Rows)as Rows1.
enough(msg=m)as E by(rewrite E;exact Rows1).
exact(Name s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Sv)))). }
destruct Cases as[Created|[Called|(child&Act&Link&Flag)]].
- pose proof(YjRG input ctxt s0 k lower x p m D U P Systems Txs Res Tx Created)as Rows.
destruct Created as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Ts&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&_).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
- pose proof(YjRH input ctxt s0 k lower x p m D U P Systems Txs Res Tx Called)as Rows.
destruct Called as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Ts&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&_).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
- exfalso;apply Busy.
assert(ev=child)by(pose proof(eq_trans(eq_sym(proj1 Root))Act)as E;now injection E);subst child.
assert(m=msg).
{ unfold Yl in Ptr,Link;rewrite Mem,Link in Ptr;now injection Ptr. }
subst m;exists(n2w 0);split;[unfold Yl in Flag|-*;rewrite Mem;exact Flag|now left].
Qed.
  Definition YjRL(start:state 64 HostMemory.HostMemory)high:=Ymw start high/\Yfe start high/\Yhq start high/\ Yih start high.
Lemma YjRM start low high:low+1<=high ->YjRL start(low+1) ->YjRL start high.
Proof.
intros Le(Systems&Txs&Res&Au).
refine(conj _(conj _(conj(YjRI start low high Le Res)_))).
- intros bo arr pl rows n bs cell sys fin rv Places Rs Run Time Req.
destruct(Systems bo arr pl rows n bs cell sys fin rv Places Rs Run ltac:(lia)Req)as(A&Rest);split;[|exact Rest].
intros s t child R Ac E T;exact(A s t child R Ac E ltac:(lia)).
- intros bo arr pl rows n bs cell en last v Places Re Run Time;exact(Txs bo arr pl rows n bs cell en last v Places Re Run ltac:(lia)).
- exact(Ym0 start(low+1)high Le Au).
Qed.
Theorem YjRN input ctxt s0 k cut(x en fin:state 64 HostMemory.HostMemory)r ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(clock(x)) ->cut+1<=clock x ->2<=clock x ->YjRL start(clock x-1) ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb6d r ->cut<=clock fin ->Yl en ev 112=Word msg ->~YiP en msg ->Yfue en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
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
Theorem YjRO input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1+1) ->YjRL start(cut+1+1) ->Yit start cut.
Proof.
intros D start U P Setters Prior x en r fin ev rec msg Cut Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:Yre en ev rec)by(change(Yre(Yj en)ev rec);rewrite Frame;exact Root).
destruct(YjRE start en fin r ev rec msg C0 Visit Re Ptr Run End Busy)as(y&Launch&Same&Tick).
assert(Ry:Yre y ev rec)by(change(Yre(Yj y)ev rec);rewrite<-Same;exact Re).
exact(YjRN input ctxt s0 k cut y en fin r ev rec msg D U P(setter_tables_up _(cut+1+1) (clock y)ltac:(lia)Setters)ltac:(lia)ltac:(lia) (YjRM start(cut+1)(clock y-1)ltac:(lia)Prior)Launch Visit Same Ry Fr Floor Gap Run End Time Ptr Busy).
Qed.
End QczQ.
Module QczR.
Import HostMemory.
Import QCY.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaI Qai Qcy Qcj Qia.
Open Scope N_scope.
  Lemma YjRP {F}(start:state 64 F)cut:clock start<cut ->Yf7 start cut.
Proof.
intros Past;split.
- intros head pre child At Prefix On Time.
pose proof(Yas _ _ _ _ At).
pose proof(Yas _ _ _ _(Yck head pre Prefix));lia.
- split.
+intros head pre site fin child At Prefix On Time.
pose proof(Yas _ _ _ _ At).
pose proof(Yas _ _ _ _(Yck head pre Prefix));lia.
+intros fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time.
pose proof(Yas _ _ _ _ Fin).
pose proof(Yas _ _ _ _ Stage).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock mid<=clock ready)in Le;lia.
Qed.
Lemma YjRQ(start:state 64 HostMemory.HostMemory)cut:clock start<cut ->YXO start cut.
Proof.
intros Past;split.
- intros head At Time;pose proof(Yas _ _ _ _ At);lia.
- split;[apply YjRP;lia|exact(proj2(proj2(YjRP start cut Past)))].
Qed.
  Theorem YjRR(start:state 64 HostMemory.HostMemory)(Work:N->Prop): (forall cut,clock start<cut ->Work cut) -> (forall cut,cut<=clock start ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) -> (forall high,cut<high ->Work high/\YXO start high) ->Work cut/\YXO start cut) ->forall cut,YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Work cut/\YXO start cut.
Proof.
intros Past Step.
assert(Sweep:forall fuel:nat,forall cut,clock start<cut+N.of_nat fuel ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Work cut/\YXO start cut).
{ induction fuel as[|fuel IH];intros cut Size U P.
- split;[apply Past|apply YjRQ];lia.
- destruct(N.lt_ge_cases(clock start)cut)as[End|Inside].
+exact(conj(Past cut End)(YjRQ start cut End)).
+apply(Step cut Inside U P);intros high Later.
destruct(YcDl QG.entry_call start(cut+1) (high+1)ltac:(lia)U P)as(Uh&Ph).
exact(IH high ltac:(lia)Uh Ph). }
intros cut;apply(Sweep(S(N.to_nat(clock start)))cut);lia.
Qed.
End QczR.
Module QJB.
Import HostMemory.
Import QCY.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaI Qai Qcy QczR QEP Quf.
Open Scope N_scope.
  Definition YjRS(start:state 64 HostMemory.HostMemory)cut:=YC QG.entry_call start cut ->YB QG.entry_call start cut ->Yit start cut.
Theorem YjRT(start:state 64 HostMemory.HostMemory)(Work:N->Prop): (forall cut,clock start<cut ->Work cut) -> (forall cut,cut<=clock start ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) -> (forall high,cut<high ->Work high/\YXO start high) -> (forall high,cut<high ->YjRS start high) ->YjRS start cut/\Work cut/\YXO start cut) ->Yj6U start/\ (forall cut,YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Work cut/\YXO start cut).
Proof.
intros Past Step.
assert(Both:forall cut,YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) -> (YjRS start cut/\Work cut) /\YXO start cut).
{ apply(YjRR start(fun cut=>YjRS start cut/\Work cut)).
- intros cut End;split;[|exact(Past cut End)].
intros _ _ x en r fin ev rec msg Time At;pose proof(Yas _ _ _ _ At);lia.
- intros cut H U P IH.
destruct(Step cut H U P(fun high L=>conj(proj2(proj1(IH high L)))(proj2(IH high L))) (fun high L=>proj1(proj1(IH high L))))as(T&W&R).
exact(conj(conj T W)R). }
split.
- intros cut U P.
destruct(YcDl QG.entry_call start cut(cut+1)ltac:(lia)U P)as(U1&P1).
exact(proj1(proj1(Both cut U1 P1))U P).
- intros cut U P;destruct(Both cut U P)as((_&W) &R);exact(conj W R).
Qed.
End QJB.
Module QczS.
Import QFi Qcpg Qcpi QcTS.
Import QEP QCY QwU QFV.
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
Import QG Qai QJ QN Qap Qa3 Qb0 QaP QeW QkN Qb6 QbR6 Qt8 QsO QfC Qgr Qgt QmN Qgy QdG Qb8 QnU Qd2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Definition YjRU:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y6s input=18 ->YUG input=62 ->le64 input 474<=200000000 ->Yy6 input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YXZ res out ->let start:=set_clock k s0 in let root:=QG.entry_call in Yj6V start/\Yj6U start/\(Yj6M start ->YcNB start) /\ ((YiPQ start \/Yg54 start) /\forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YwX start lower/\YgA4 start(lower+1)) /\ (Yj6O start ->YPs start ->Yhl start ->QCL.Ye2q root start YYi) /\ (Yj6O start ->YPs start ->Yhl start ->forall b,reached root start YaM b ->Yg2f start b/\YlE YaM b(YjA start)YZi) /\ YjN5 start/\withdrawal_inputs start/\(forall lower,YC root start(lower+1) ->YB root start(lower+1) ->YXO start lower).
End QczS.
Module QczT.
Import Qcpi QcTS.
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
Import Qgr QeW QJ QN QmN.
Import BBCopy.
Import Qa3 QaP Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczT.
Module QczU.
Import Qcpi QcTS.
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
Import Qgr Qa3 QaP QeW QJ QN QmN Qap.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczU.
Module QczV.
Import Qcpi QcTS.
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
Import Qgr QeW QJ QN QmN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczV.
Module QczW.
Import Qcpi QcTS.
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
Import Qgr QeW QJ QN QmN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczW.
Module QczX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX QPM QP4 QaP QbW Qab.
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
Import QT QJ QN QG.
Import words.
Import Qby QaH.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QG QbW Qak QQ Qhy QaX QaT QhI QbY Qab Qat QfS Qa9 QbX QtV QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QQf Qat Qby QN QT QJ QG QQ QaX QaT Qab QbX QtV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import QNI Qb1F QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QaM Qgk QfF Qat Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QlT QhK QhO QcZT QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import QbW QG2 QHj QG QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh Qbh1 QbF Qup QaT Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QbW QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM Qhy QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv QN QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qa2 QoP Qbp QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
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
Import Qgr QaM QmN QcIP Qak QS7 QkV Qh5.
Import Q5d Q6K QUh.
Import Qas FrameIterationWork Qa3 QaP QQ QaH QhK Qn6 QqK QcG QN QG.
Import QpX Qoz QgQ Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QfI QcU5 QpB Qcs QJ.
Import BBCopy.
Import Qab QoF Qn8 QgZ Qbp QT Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp QfI QcG QaH.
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
Import Qc3z QSB QbY QT QJc QqO QuY QcII QQ QJ Qab QXX QN QG QcIL QcIP Qak Q6K Q1J QKn Qc3y QkV Qh5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QbW Qhy QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qak QdO Qab Qlf QaQ QT QQ QJ QN QED Qat QiN Qas QG QqB QaT QDm Qt5 QNq QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QaH QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Q5P.
Import Q9C Qhv QSB QLC QbY.
Local Opaque evaluate.
Import QLC QTi QTO.
Local Opaque evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma entry_head {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yae en ->exists init j head ls rv last,reached QG.entry_call start(Seq Yeb Yfs)init/\earlier_transactions init head j/\ reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))) /\ evaluate(Yln,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ Yj en=Yj last/\clock en+1<=clock last/\clock last+2<=clock head.
Proof.
intros M Root.
destruct(YcpN start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u/\clock en+1<=clock u).
{ inversion Called;subst;split;[reflexivity|].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs9&_&_&Tick)end.
pose proof(N.neq_0_lt_0(clock u));change(clock u-1+1<=clock u);lia. }
destruct Fen as(Fen&Tu).
destruct(Yefh start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock last<=clock head-1-1)in Time.
exists init,j,head,ls,rv,last;split;[exact R|split;[exact Hist|split;[|split;[exact Run|split;[exact(eq_trans Fen Fu)|]]]]].
- eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter].
- assert(clock head>=2)by(destruct Enter as(vs8&_&_&Tk);cbn in Tk;lia);lia.
Qed.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
    End QczX.
Module QczY.
Import QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QeW QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import QeW Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import QeW.
Import HostMemory.
Import Parameters SourceSemantics.
Import QeW QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  End QczY.
Module QczZ.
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
Import QJ QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import QJ QN QhK QcJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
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
Import Qgr QaM QJ QN QmN QS7 Qh5 QhK QcJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qna QJ Qab QN Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF QJ QN Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qcpi QcJ.
    End QczZ.
Module Qcza.
Import QcSr Qr2 QhQ QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QN QG Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF Qai QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QG QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QG Qai QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qr2 Q2K Qai QN Q2g QG QkV.
Import ListNotations.
Import Qcpi Qhv QbL QcJ QTO Qcxt QcyI QaI.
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
Import Qai QJ QN QG QaT QkV.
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
Import Qai QJ QbL QN QG QkV QhK QcJ QcSr.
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
Import Qr2 Qgr QaM Qai QJ QN QG QmN QS7 QaI QkV QbL Qh5 QhK QcJ.
Import ListNotations.
Import QcSr Qr2 QhQ QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QN QG Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF Qai QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QG QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QG Qai QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qr2 Q2K Qai QN Q2g QG QkV.
Import ListNotations.
Import Qcpi Qhv QbL QcJ QTO Qcxt QcyI QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YjRV input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Yhq start(cut+1+1) -> (cut<=clock start ->Ymw start(cut+1+1) /\Yfe start(cut+1+1)) ->Yg4A start(cut+1) /\(cut<=clock start ->YiOS start(cut+1)).
Proof.
intros D start U P R Returns.
destruct(Ycd _ _ _ U P)as(Up&Pp).
destruct(N.le_gt_cases cut(clock start))as[Limit|Late].
- destruct(Returns Limit)as(Sys&Tx).
pose proof(YjNs input ctxt s0 k(cut+1)D U P Sys Tx R)as Cr.
split;[exact Cr|intro _Limit].
refine(YjQC input ctxt s0 k D cut Up Pp _ R Sys Tx Limit).
intros x m At Time Name;exact(Cr x m At ltac:(lia)Name).
- split;[|intro Bad;lia].
intros x m At Time;exfalso;pose proof(Yas _ _ _ _ At);lia.
Qed.
  Theorem YjRW input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YbI start(cut+1) ->Yhq start(cut+1+1) ->Yfe start(cut+1+1) ->Yhq start(cut+1) ->Yih start cut.
Proof.
intros D start U P Seeds Prior Txs Here.
destruct(YjRV input ctxt s0 k cut D U P Prior(fun _=>conj(Yvd input ctxt s0 k(cut+1)D U P Seeds)Txs))as(Cr&Wr).
pose proof(YhrK input ctxt s0 k cut D U P Here)as Pack.
exact(YiPP input ctxt s0 k cut D U P(Yhhp _ _(YhkN _ _ Pack))Cr Wr).
Qed.
End Qcza.
Module Qczb.
Import QhQ QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng SiteTracker QbF Qx4.
Import Qwz QVF QQi QiB QT Qap Qai Qna QJ Qab QN QG Qil QiK QmD QjF.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbF Qai QJ QN QG Qap QjF QcK.
Import Parameters.
Import extra.
Import Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 QbBL Qai Qab QbF.
Import Qil SiteTracker.
Import QiK QjF Qdx QG QJ QN QT QVF Qap Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qap QG QJ QN QT Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import Qat Qas.
Import ffi.
Import QG Qai QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QfF QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Q2K Qai QN Q2g QG QkV.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import Qcpi Qhv QbL QcJ.
Import Qcza.
  Theorem YjRX input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall cut,YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Yhq start(cut+1)) -> (forall cut,YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->cut<=clock start ->Ymw start(cut+1+1) /\Yfe start(cut+1+1)) ->Yj6V start.
Proof.
intros D start Steps Returns cut U P.
destruct(Ycd _ _ _ U P)as(Up&Pp).
destruct(YjRV input ctxt s0 k cut D U P(Steps(cut+1)Up Pp) (Returns cut U P))as(Cr&Wr).
pose proof(YhrK input ctxt s0 k cut D U P(Steps cut U P))as Pack.
exact(YiPP input ctxt s0 k cut D U P(Yhhp _ _(YhkN _ _ Pack))Cr Wr).
Qed.
End Qczb.
Module Qczc.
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
Import Parameters.
Import SourceSemantics.
Import QN Qql QEF QZ Qaj Qap Qaa Qcf Qbo QaK QJ QG QT QQ QjM Qaq QbK QlI QBV QtB Qfx Qac Qfa QbcH QyE Qkh Qbf QAB QO8 Qak QrZ Qco Qbv Qf2 Qmx Qg0 Qli Qi9 QrV QAb Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YjRY(o:S)ev rec(x:S):=rjbL o ev rec x/\record_words o x rec/\Yl x ev 88=Yl o ev 88.
Lemma setup_data(o x z:S)ev rec:Yx z=Yx x ->YjRY o ev rec x ->YjRY o ev rec z.
Proof.
intros E(L&W&H);split;[exact(rjbL_data o x z ev rec E L)|].
split;[intros i I|];unfold Yl;rewrite(f_equal fst E:memory z=memory x);[exact(W i I)|exact H].
Qed.
Lemma YjRZ(x z o:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YjRY o ev rec x ->rjbL o ev rec z -> (forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w -> (w2n a<w2n ev \/a=(ev+n2w 88)%w) ->memory z a=memory x a) ->YjRY o ev rec z.
Proof.
intros(_&Roof&_)Gap(_&W&H)L Keep;split;[exact L|].
change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=96 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- intros i I;transitivity(Yl x rec i);[|exact(W i I)].
assert(E:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
apply Keep;[lia| | |left;lia];intro Bad;apply(f_equal w2n)in Bad;rewrite O in Bad by lia;lia.
- transitivity(Yl x ev 88);[|exact H].
apply Keep;[rewrite O by lia;lia| | |right;reflexivity];intro Bad;apply(f_equal w2n)in Bad;rewrite !O in Bad by lia;lia.
Qed.
Lemma setup_store(x z o:S)ev rec a e r:YwN[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRY o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->YjRY o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
refine(YjRZ x z o ev rec Fe Gap Ix(Yfxg x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)_).
pose proof(proj1 Ix)as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
intros addr _ _ _ Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
assert(i=72 \/i=184)by(cbn in In;intuition lia).
destruct Aw as[Low|Same];[rewrite Off in Low by lia;lia|apply(f_equal w2n)in Same;rewrite !Off in Same by lia;lia].
Qed.
Theorem YjRa(start e y o:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(YjRY o ev rec)site f args) ->YjRY o ev rec e ->evaluate(Ydu(Yh f0),e)=(r,y) ->YaX r ->YjRY o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRY o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function YsO 5)(Ydu(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YCA _ e Q T _(Yqm _ _ Q T YsO _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Words&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
assert(Step:YcN f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YgXl _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(YiVj x ev rec 88 Fe Gap Sx eq_refl)as(K&_&_&_&_&Apart&_).
exact(proj2(proj2(YD9 _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(YjRZ x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yq by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
refine(YjRZ x z o ev rec Fe Gap Ix(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YJ]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qczc.
Module Qczd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb2 QT Qb1 QaF Qap Qft QbD Qah QcMS Qpf QQ Qac Qai QJ Qab QcYx QcRu QY QaJ QN QG QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qql Qczc QEF Qbo Qgp QZ Qaa Qvj QlI.
Lemma YjRb input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre r,evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Ygd op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros pre r Run Flow.
assert(Inv:YjRY h ev rec pre).
{ refine(YjRa start h pre h _ ev rec r Kind(proj1 M)Root Mh Fr Gap _ _ Run Flow).
2:{ change(YjRY(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St&Obs) &BG) &_).
destruct(YiLl input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next&_) &Bz) &Keep).
refine(YjRZ x z h ev rec Fr Gap Full(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- intros q LowQ _ _ _;exact(Keep q LowQ). }
destruct Inv as(L&Words&Log);split;[exact L|];split.
- intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yl x rec i)Eq).
- intros _;rewrite Log;exact(f_equal(fun x=>Yl x ev 88)Eq).
Qed.
End Qczd.
Module Qcze.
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
Import Parameters.
Import SourceSemantics.
Import QN Qql QEF QZ Qaj Qap Qaa Qcf Qbo QaK QJ QG QT QQ QjM Qaq QbK QlI QBV QtB Qfx Qac Qfa QbcH QyE Qkh Qbf QAB QO8 Qak QrZ Qco Qbv Qf2 Qmx Qg0 Qli.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbeT Qbl.
Definition price_before(f0:decl 64):=before_mark Ysz(Ydu(Yh f0)).
Definition YjRc f:=YsO f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma YjRd f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yjk Yns(effect_function YjRc 5)(price_before f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition YjRe(o:S)ev rec(x:S):=rjbL o ev rec x/\Yl x ev 32=Yl o ev 32.
Lemma YjRf(o x z:S)ev rec:Yx z=Yx x ->YjRe o ev rec x ->YjRe o ev rec z.
Proof.
intros E(L&H);split;[exact(rjbL_data o x z ev rec E L)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact H.
Qed.
Lemma YjRg(x z o:S)ev rec a e r:YwN[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRe o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->YjRe o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
split;[exact(Yfxg x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)|].
transitivity(Yl x ev 32);[|exact(proj2 Ix)].
pose proof(proj1 Ix)as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YjRh(start e y o:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(YjRe o ev rec)site f args) ->YjRe o ev rec e ->evaluate(price_before f0,e)=(r,y) ->YaX r ->YjRe o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRe o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(YjRf o x z ev rec E)).
pose proof(YjRd f0 Kind)as Check.
refine(YCA _ e Q T _(Yqm _ _ Q T YjRc _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcN f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(K:Yna ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:YvG x ev(ev+n2w 32)%w).
{ pose proof Sx as((_&_&_&base&sp&cap&fp&top&Lb&_&Lc&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as<-;rewrite Lc in Hc;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YD9 _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B&Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ transitivity(Yl x ev 32);[apply Mem;left;rewrite Yq by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' f args Wr Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YjRg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qcze.
Module Qczf.
Import Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQR QK4 Qon QT QQ Qap QZ Qbe Qax Qer Qa2 Qa7 QJ.
Open Scope N_scope.
Import QbeT QaM QbeR.
Definition YjRi {F} p(s:state 64 F)q u:Prop:=forall target x,caller_path Ysz target x q u ->caller_path Ysz target x p s.
Lemma YjRj {F} k sh name args q(s t:state 64 F)ret vs b ls rt val z:evaluate(DecCall k sh name args q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)name vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->YjRi(DecCall k sh name args q)s q(set_var k val(set_locals(locals s)z)).
Proof.
intros E Read Look Body target x Path.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Read,Look in E.
destruct(clock s=?0)eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate,Body in E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[A B];apply bool_decide_spec in A,B.
assert(Ent:entry_call s name args b ls rt)by(exists vs;auto).
eapply after_bind;[reflexivity|exact Ent|exact Body|exact A|exact B|exact Path].
Qed.
Theorem YjRk {F} fuel p root(start s t:state 64 F)ev ret tail n:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,YjRi p s tail u/\reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\globals u=globals s/\ forall off,off<232 ->off<>16 ->Yl u ev off=Yl s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as<- <-;exists st,last;split;[intros target x P;exact P|];split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Ygdi s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YI _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&Lift&R&Tail&Exit&Gu&Cells).
exists u,final;split;[intros target x P;exact(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Call target x(Lift target x P))|];split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End Qczf.
Module Qczg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Import QN QQ Qap QaG QZ QbeQ Qss Qczf Qa52 QJ Qab QaM Qaj Qaeb Qtc Qax Qer QfR QaMt Qir QaeL QakG QT QacG QbeN QbeP QbeL Qft QCO Qbeg Qa1 Qly Qac QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YjRl {F}(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Ygdf key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YjS i j k l) /\ YjRi(Ygdf key tail)s(Y6P tail)u/\ reached(Ygdf key tail)s(Y6P tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y6P tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args L Body)as L1.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygdf key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YhN);(strlit "n1",YhN);(strlit "s2",YhN);(strlit "n2",YhN)],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdG2 entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddY entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
pose proof(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail Arg Look Call)as L2.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd71 st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygdb u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCO[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygde entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
assert(Lift:YjRi(Ygdf key tail)s(Y6P tail)u)by(intros target x P;exact(L1 target x(L2 target x P))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YgdY entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
Theorem YjRm {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(Ygdf(YhS op)tail)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YjS i j k l) /\ YjRi prog s(Y6P tail)at_payment/\ reached prog s(Y6P tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y6P tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(YjRk 8 prog prog s s t ev rv(YgeV op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Scan&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(Qly.YTk _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(Ygdf(YhS op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(YjRl u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Next&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact Equote).
assert(Lift:YjRi prog s(Y6P tail)paid).
{ intros target x Path;apply(Scan target x).
eapply after_dec;[reflexivity|exact Read|reflexivity|exact(Next target x Path)]. }
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj Lift(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent)))))))))))))).
Qed.
End Qczg.
Module Qczh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Import words.
Import Parameters.
Import QN Qbl QbeT QT Qft Qbeh QQ Qap QaG QZ QJ Qi9 QU Qab Qss Qaeb Qtc Qczg Qa5 QY QaM QcA QbeS Qac Qag Qcu Qbv Qbex QlI QjM Qbey Qax QGo Qa7 Qlk Qbe7 Qbez QbD Qar BBCopy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YjRn {F} op(h:state 64 F)ev cur:=forall z,evaluate(before_mark Ysz(Yh(Yax op)),h)=(None,z) ->length_at z ev cur.
Theorem YjRo {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let p:=Yh(Yax op)in exists(en closed next last:state 64 F)result a b c d i j k l(fee delta:word 64),reached p s Ydm en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydm,en)=(Some(panSem.Return result),closed) /\ reached p s(Ygdn op)next/\ evaluate(Ygdn op,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ FLOOKUP(locals next)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals next)(strlit "out_size")=Some(YjS i j k l) /\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta) /\ (YF en ev ->Yl en ev 32=panSem.Word cur ->Yl next ev 32=panSem.Word(cur+delta)%w/\YF next ev) /\ (YjRn op s ev cur ->length_at en ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YjRm op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Lift&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Ygdp op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
exists en,closed,next,last,result,a,b,c,d,i,j,k,l,fee,delta;split;[exact Reach|split;[exact Arg|split;[exact Expand|split;[exact(reached_trans _ _ _ _ _ _ Pay After)|split;[exact Tail|split;[exact(eq_trans OuterExit InnerExit)|]]]]]].
split;[rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off|].
split;[rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size|].
split;[exact Fee|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]].
split.
2:{ intro Writers;apply(YgeX finish en ev cur(eq_sym Snapshot)).
destruct(Yhh _ _ _ _(Ygdo op Op)_ _ _ _ _(reached_root _ paid)Body)as(caller&stop&Path&_).
destruct(YfS _ _ _ _ _ Path)as(z&Z&Frame).
rewrite Prefix in Z;injection Z as<-.
destruct(YfS _ _ _ _ _(Lift _ _ Path))as(early&Exec&Same).
exact(YgeX early finish ev cur(eq_trans Frame(eq_sym Same))(Writers early Exec)). }
intros Active Length;split.
- unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygdk en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active Length Arg Expand).
- unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(Ydm,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active).
Qed.
Theorem YjRp {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let p:=Yh(Yax op)in exists(expansion closed entry final:state 64 F)cost_result started off size delta,reached p s Ydm expansion/\Ya expansion(strlit "expand_by")delta/\ evaluate(Ydm,expansion)=(Some(panSem.Return cost_result),closed) /\ reached p s(Yh guestFn_generic_call)entry/\ evaluate(Yh guestFn_generic_call,entry)=(Some(panSem.Return started),final) /\(started=ValWord(n2w 1) ->Yj t=Yj final) /\ Ya entry(strlit "out_start")off/\Ya entry(strlit "out_size")size/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (size=n2w 0 \/w2n off+w2n size<=w2n cur+w2n delta) /\ (YF expansion ev ->Yl expansion ev 32=panSem.Word cur ->YF entry ev/\ Yl entry ev 32=panSem.Word(cur+delta)%w/\ (size=n2w 0 \/w2n off+w2n size<=w2n(load_table(memory entry)ev 32))) /\ (YjRn op s ev cur ->length_at expansion ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YjRo op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(en&closed&next&last&result&a&b&c&d&i&j&k&l&fee&delta&At&Arg&Expand&After&Tail&Outer&Off&Size&Fee&Limit&Capped&Fits&Stored&Before).
destruct(YgfM op next last a b c d i j k l rv Op(eq_trans(YlT _ _ _ _ After)(proj1 M))Off Size Tail)as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(reached_trans _ _ _ _ _ _ After Visit)as Site.
assert(Actual:Y8U(YpE op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE op)))(snd(Yls(YpE op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(YgfN op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
assert(Exit:started=ValWord(n2w 1) ->Yj t=Yj final).
{ intros ->;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val&z' &u&A&L&B&K&Back).
rewrite Args in A;injection A as<-;rewrite LocalLook in L;injection L as<- <- <-;change(evaluate(Yh guestFn_generic_call,set_locals ls(dec_clock site))=(Some(panSem.Return val),z'))in B;rewrite Body in B;injection B as<- <-;rewrite TailRun in K;injection K as<-.
assert(End:snd(Yls(YpE op))=after_started)by(destruct Op as[->| ->];reflexivity).
rewrite End in TailRun;apply started_skip in TailRun;[rewrite Outer,Middle,Back,TailRun;reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
eexists en,closed,_,final,result,started,_,_,delta;split;[exact At|split;[exact Arg|split;[exact Expand|split;[exact Entry|split;[exact Body|split;[exact Exit|split;[exact Foff|split;[exact Fsize|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]]]]]]]]].
split;[|exact Before].
intros A L;destruct(Stored A L)as(Length&Enext);destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yl site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite Keep;[exact Length|intro Eq;apply Qa7.YdI in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
split;[exact Act|split;[exact Same|]].
change(YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
Lemma YjRq {F} op(h t en:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->Yl h ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl h ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybn en ->YjRn op h ev cur ->Ygd0 en ev.
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run R Helpers.
destruct(YjRp op h t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(x&closed&entry&final&exp_result&started&off&size&delta&At&Arg&Expand&Visit&Call&Exit&Off&Size&Limit&Capped&Window&Placed&Before).
pose proof(YgfW op h entry en Op(proj1 M)Visit R)as Eq.
subst entry.
destruct(Before Helpers)as(A&L).
exists off,size;exact(conj Off(conj Size(proj2(proj2(Placed A L))))).
Qed.
Corollary YjRr {F} op(h t en:state 64 F)ev rv: (op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->Yad h ev ->YZ h ->YeD h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybn en ->YjRn op h ev(load_table(memory h)ev 32) ->Ygd0 en ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R.
destruct(Ywc h ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
exact(YjRq op h t en ev _ _ rv Op M Fr Ev Gas Cap Len Roof Al Run R).
Qed.
End Qczh.
Module Qczi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qbv Qb2 QT Qb1 QaF Qap Qft QbD Qah QcMS Qpf QQ Qac Qai QJ Qab QcYx QcRu QY QaJ QN QG QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qczc QEF Qgp QZ Qaa Qvj.
Import Qbv Qcze Qczh Qbl QbeT Qco.
Lemma YjRs input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->YjRn op h ev(load_table(memory h)ev 32).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Ygd op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros pre Run.
assert(Same:before_mark Ysz(Yh(Yax op))=price_before(Yax op))by(destruct Lop as[->| ->];reflexivity).
rewrite Same in Run.
assert(Inv:YjRe h ev rec pre).
{ refine(YjRh start h pre h _ ev rec None Kind(proj1 M)Root Mh Fr Gap _ _ Run Logic.I).
2:{ change(YjRe(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St&Obs) &BG) &_).
destruct(YiLl input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next&_) &Bz) &Keep).
refine(conj(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- transitivity(Yl x ev 32);[|exact(proj2 Full)].
apply Keep;rewrite Yq by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St&_) &_) &Len).
split;[exact(proj1(proj1 St))|rewrite Len;apply Ybx].
Qed.
End Qczi.
Module Qczj.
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
Import QbeA Qb1 Qap QQ Qq8 QJ Qab QN QG Qlk Qar Qbwb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbe9 Qbdv Q18 Qbe7 Qbwk Qbdr QEF Qcpf QbJ Qbu.
Lemma YjRt input ctxt s0 k(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ymc s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc s ev rec ->Ygd0 s ev ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YHq s t ev rec.
Proof.
intros D R M Arena Fr Gap St Args Chain N Log Fits Run.
pose proof(YgcW s t ev rec(proj1 M)Arena Fr Gap St Log Args Run)as Site.
pose proof(YgdC s t ev rec tail root stack Chain N M Arena Fr Gap St Log Site)as Entry.
destruct(YgdF input ctxt s0 k s t ev rec tail root stack D R Fr Gap Log Entry)as(child&cr&msg& (_&Cur&_) &_& (_&Words&_) &_&_&_&_&Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+rewrite Cur in Lookup;injection Lookup as<-;exact(Out Fits).
+exact(proj1(YhFc input ctxt s0 k s t ev rec D R M Arena Fr Gap St Args Run)fresh Lookup).
Qed.
End Qczj.
Module Qczk.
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
Import Parameters.
Import SourceSemantics.
Import QN QmM QEF Qaj QZ Qap Q7k Qql Qaa Qcf QaK QaO QQ QvD Qa4 QT QJn Qbr Qa5z Qco QbEF Qbo QbcH QC7 QaB QsU Qam Qb1 Qlk QbEC Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjRu {F}(o s:state 64 F)ev rec:=YdX o s ev rec/\record_words o s rec.
Lemma YjRv {F}(o s t:state 64 F)ev rec:Yx t=Yx s ->YjRu o s ev rec ->YjRu o t ev rec.
Proof.
intros E(B&W);split;[exact(YsT o s t ev rec E B)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory t=memory s);exact(W i I).
Qed.
Lemma YjRw {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YjRu o s ev rec ->YjRu o t ev rec.
Proof.
intros Fr Gap Gl Keep(Bank&Old);split;[exact(YfxZ s t o ev rec Fr Gap Gl Keep Bank)|].
intros j J;unfold Yl;rewrite Keep;[exact(Old j J)|].
intros i I E;apply(f_equal(@w2n 64))in E.
assert(i<=216)by(cbv[Ykg List.In]in I;intuition lia).
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YjRx {F}(s t o:state 64 F)ev rec a e:YwN Ykg a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YjRu o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev dst v Safe(proj1(proj1(proj1(proj1 Bs))))A V)as(i&scalar&In& -> & ->).
exact(YjRw s t o ev rec Fe Gap(proj2(Ybr _ _ _ _ Run)) (fun addr Away=>proj2(proj2(YbT _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.
Lemma YjRy {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YqQ,s)=(None,t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1(proj1 Bs))))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3)(YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YjRw s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykg List.In];auto 8.
Qed.
Lemma YjRz {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YLr,s)=(r,t) ->YaX r ->YjRu o t ev rec.
Proof.
intros M Fr Gap(Q&W)Run Flow;split.
- exact(Yfxc s t o ev rec r M Fr Gap Q Run Flow).
- intros i I;transitivity(Yl s rec i);[|exact(W i I)].
exact(YgXm YLr s t ev rec 2 r reject_push_effect M Fr Gap(proj1 Q)Run Flow(rec+n2w i)%w(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.
Lemma YjS0 {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YjRx s u o ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YjRx u v o ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YjRy v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YjRz w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.
  Theorem YjS1 {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YjRu s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjRu s u ev rec).
{ apply(YjRw s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
pose proof(YjS0 u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(YjRv s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
End Qczk.
Module Qczl.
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
Import Parameters.
Import QT QU QgH Qgp Qvj Qee QaF QbQ Qap QaG Qft QQ Qbc Qay QJ Qab Qa9C Qgz QN QJ8 Qao QfP Qbwb Qbwe Qa7 QZ Qbu.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbsE QbWz Qbwf QbwB QbwC QBh Qbu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcpf QbcC QbF.
Definition YjS2(a y:S)ev rec:=YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y/\ (forall i,i=72 \/i=80 ->Yl y rec i=Yl a rec i).
Definition YjS3(a:S)op ev rec lower:= (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->lower<=clock y ->YHq a y ev rec) /\ (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->lower<=clock y ->YjS2 a y ev rec).
Lemma YjS4 op(a out:S)ev rec lower:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YjS3 a op ev rec lower ->evaluate(Yz,a)=(None,out) ->lower<=clock out ->YHq a out ev rec.
Proof.
intros Kind Fetch M Fe Gap(Success&Failed)Call Time.
pose proof(reached_root Yz a)as Site.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN7 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNy op Valid))as Fn.
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YBO Yz a en z op _ _ rv(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YHq a(Yj z)ev rec).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(YBN Yz a en z op _ _ exn(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YjS2 a z ev rec).
{ change(YjS2 a(Yj z)ev rec).
rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez&Cz&Bz&Slots).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(YHq a(Yj out)ev rec).
rewrite End;change(YHq a u ev rec);split.
+intros i I;unfold Yl;rewrite Words by exact(proj2(Yz5 ev rec i Fe Gap I)).
exact(Slots i I).
+intro No;exfalso;apply No;unfold YF;rewrite Keys by(now left);exact Ez.
Qed.
End Qczl.
Module Qczm.
Import Qczh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbZ1 QbEJ QGj QNA QbWz QT Qap QaG Qft QaM QQ QbF QjM Qbc Qac Qai QJ Qab QlI QY QN QG Qlk QGo Qbwb Qbwp Qbwe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwo Qbwg Qbwk Qb1 Qbu Qbf1 Qfp.
Import BBCopy QZ QT Qap QaG Qft QbD QQ QJ Qbv QN Qlk Qar.
Import Qql Qczj Qczk Qcpf QEF Q18 QbcH QbJ QGj QbEJ Qbe9 Qhb.
Lemma YjS5(en mid post fin t:S)ev rec flag rv:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaE en ev rec ->evaluate(Ybn,en)=(Some(panSem.Return flag),mid) ->flag<>ValWord(n2w 1) ->Yj post=Yj mid ->mapped post ->evaluate(QGj.after_started,post)=(Some(panSem.Return rv),fin) ->Yj t=Yj fin ->YHq en t ev rec.
Proof.
intros M Fr Gap St Call Reject Fp Mp Tail Exit.
destruct(YjS1 en mid ev rec flag M Fr Gap St Call Reject)as(_&Live).
assert(Post:YjRu en post ev rec).
{ change(YjRu en(Yj post)ev rec);rewrite Fp;exact Live. }
change(YHq en(Yj t)ev rec);rewrite Exit;change(YHq en fin ev rec).
destruct Post as(Bank&Words);split.
- intros i I;assert(Small:i<=96)by lia;transitivity(Yl post rec i);[|apply Words;lia].
exact(YgXm _ post fin ev rec 1 _ started_tail_checked Mp Fr Gap(proj1 Bank)Tail Logic.I(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))).
- intro Bad;exfalso;apply Bad.
exact(proj1(proj1(proj1(YOV post fin en ev rec _ 1 _ started_tail_checked Mp Fr Gap Bank Tail Logic.I)))).
Qed.
Lemma YjS6 input ctxt s0 k lower(a h t:S)op ev rec tail root stack rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Yad h ev ->YZ h ->YeD h ->nested_frames root stack((ev,rec)::tail) ->YjRn op h ev(load_table(memory h)ev 32) -> (forall pre,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->YaC pre ev rec tail/\YaE pre ev rec/\Yqc pre ev rec/\record_words a pre rec) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->lower<=clock t ->YHq a t ev rec.
Proof.
intros D start U P Hit Kind M Fr Gap Ev Buffer Arena Copy Nest Helpers Prefix Run Time.
set(f:=Yax op)in*.
assert(Args:fst(Yls(Yh f))=fst(Yls(YpE op)))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f)))QGj.after_started))by(unfold f;destruct Kind as[->| ->];reflexivity).
destruct(YfRT op _ h t rv Kind Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre Pre)as(Chain&Stack&Log&Words).
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
pose proof(path_mapped _ _ _ _ M R)as Men.
assert(Pub:YHq en t ev rec).
{ destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exact(YjS5 en mid post fin t ev rec flag rv Men Fr Gap St E Fail Fp Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
pose proof(Ya7 _ _ _ _ _ _ _ _ R Run E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P Reach ltac:(lia))as Ga.
pose proof(YjRr op h t en ev rv Kind M Fr Ev Buffer Arena Copy Run R Helpers)as Fits.
change(YHq en(Yj t)ev rec);rewrite Eq.
refine(YjRt input ctxt s0 k en mid ev rec tail root stack D Reach Men Ga Fr Gap St Q _ Nest _ Fits E).
- refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
exact(Yhj pre en ev rec _(eq_sym(f_equal fst Data:memory pre=memory en))(proj2(proj2 Chain))).
- intros l Cell;apply Log;unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
split;[|exact(proj2 Pub)].
intros i I;rewrite(proj1 Pub i I);unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);apply Words;lia.
Qed.
End Qczm.
Module Qczn.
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
Import Parameters.
Import SourceSemantics.
Import QN QEF Qaj QZ Qap Q7k Qql Qaa QQ QvD QT QbEF QbcH QC7 QsU Qam Qb1 Qlk Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbZ5 QZ QmC Qb1 Qaa Qap Q7k Qql QQ Qf2 Qac QN Qlk QbEK Qar Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qczk Qf2.
Local Example refund_quiet_l:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YjS7 {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(YjRx s u o ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YjRx u v o ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YjRy v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YjRz w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.
Lemma YjS8 {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YaE s ev rec ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->YjRu s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjRu s u ev rec).
{ apply(YjRw s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
apply(YjRv s last t ev rec).
{ unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity. }
destruct Cases as[->| ->].
- exact(YjS7 u last s ev rec err Mu Fr Gap Iu Branch).
- assert(Gu:YZ u)by(unfold YZ,YaH in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
split;[exact(Yfxl u last s ev rec err Mu Fr Gap Gu Au(proj1 Iu)Branch)|].
intros i I;transitivity(Yl u rec i);[|exact(proj2 Iu i I)].
apply(proj2(YgRU u last rec err Mu Gu Au Branch));right.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qczn.
Module Qczo.
Import Qczh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QbZ1 QbEJ QGj QbWz QT QaF Qap QaG Qft QaM QQ QbF QjM Qbc Qac Qai QJ Qab QlI QY QN QG QGo Qbwb Qbwp Qbwe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwo Qbwg Qbwk Qb1 Qbu Qbf1 Qfp.
Import BBCopy QZ QT Qap QaG Qft QbD QQ QJ Qbv QN Qar.
Import Qql Qczj Qcpf QEF Q18 QbcH QbJ QGj QbEJ Qbe9.
Import Qczl Qczm Qczn QmC Qbo Qa2 Qgp Qhh Qih.
Lemma YjS9 input ctxt s0 k lower(a:S)op ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=244 \/op=250) ->mapped a ->Yad a ev ->YZ a ->YeD a ->YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc a ev rec -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->YjRn op h ev(load_table(memory h)ev 32)) -> (forall h pre r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88)) ->YjS3 a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev&Cur&Chain)Nest Log Help Prefix.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- intros h t v R Eq Run Time.
refine(YjS6 input ctxt s0 k lower a h t op ev rec tail root stack v D U P(reached_trans _ _ _ _ _ _ Site R)Kind(path_mapped _ _ _ _ M R)Fr Gap _ _ _ _ Nest(Help h R Eq)_ Run Time).
+change(YF(Yj h)ev);rewrite Eq;exact Ev.
+change(Yad(Yj h)ev);rewrite Eq;exact Buffer.
+change(YZ(Yj h));rewrite Eq;exact Arena.
+change(YeD(Yj h));rewrite Eq;exact Copy.
+intros pre Pre.
destruct(Prefix h pre None R Eq Pre Logic.I)as(((St&Obs) &_) &Words&Same).
refine(conj(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_))(conj St(conj _ Words))).
*apply(YqU a pre ev rec _ _ Chain(proj1(Yra _ _ _ _ _ Nest))).
intros p I;rewrite(Obs p I);exact(f_equal(fun z=>memory z p)Eq).
*intros l Cell;apply Log;rewrite<-(Same eq_refl);exact Cell.
- intros h t err R Eq Run Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
set(f:=Yax op)in*.
assert(Args:fst(Yls(Yh f))=fst(Yls(YpE op)))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f)))QGj.after_started))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Live:YaE t ev rec/\record_words a t rec).
{ destruct(YfRU op _ h t err Kind Args Cut Mh Run)as[Early|(pre&en&mid&Pre&Data&Visit&Q&E&Exit)].
- destruct(Prefix h t _ R Eq Early eq_refl)as(((St&_) &_) &Words&_);exact(conj St Words).
- destruct(Prefix h pre _ R Eq Pre Logic.I)as(((St&_) &_&Ga) &Words&_).
pose proof(YeG pre en ev rec(eq_sym Data)St)as Se.
assert(Ge:YZ en).
{ unfold YZ,YaH in*;rewrite<-(f_equal snd Data:globals pre=globals en);exact Ga. }
pose proof Ge as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof Se as(_& (base&cap&top&_&_&T&B&_) &_).
rewrite Sp in T;injection T as<-.
assert(Ar:child_arena en rec)by(exists fp,sp;auto).
destruct(YjS8 en mid ev rec err(path_mapped _ _ _ _ Mh Visit)Fr Gap Ge Ar Se E)as((Active&_) &Keep).
change(YaE(Yj t)ev rec/\record_words a(Yj t)rec).
rewrite Exit;split;[exact Active|].
intros i I;change(Yl mid rec i=Yl a rec i);rewrite(Keep i I).
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact(Words i I). }
destruct Live as(( (A&C&Empty&_) &_) &W).
refine(conj A(conj C(conj Empty _)));intros i I;apply W;lia.
Qed.
End Qczo.
Module Qczp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb2 QT Qb1 QaF Qap QbD Qah QcMS Qpf QQ Qac Qai QJ Qab QcYx QcRu QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qczc QEF Qgp Qvj.
Import Qczd Qczi Qczo Qczl Qcpf Q18 QbJ Qbu BBCopy.
Lemma YjSA tail root stack input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->YeD a ->Yqc a ev rec ->YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YHq a u ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Copy Log Chain Nest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YjS4 op a u ev rec lower _ Fa Ma Fr Gap _ Body Low).
- destruct Lop as[->| ->];cbn[List.In];tauto.
- exact(YjS9 input ctxt s0 k lower a op ev rec tail root stack D U P Site Lop Ma Pb Arena Copy Chain Nest Log(YjRs input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2) (fun h pre r R F=>YjRb input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h R F pre r)).
Qed.
End Qczp.
Module Qczq.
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
Import QN QJ QG QaH Qbp QaP Qa3 FrameIterationWork Qcp9 QjX QcE Qsu QbS Qam QaF Qab QcpC QmM QcpP Qar BBCopy QaG Qku QcpR Qay Qao Qcm QkJ Qb4 QDh QbJ Qbu Qb1 QbD Qj7 Qpd Qcpf Qai QdM Qq7 QgA Qzs QhV Qczp Q18 Qhb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Definition YjSB(start:St)cut:=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->YZO x ->~Yl3 head ->Yb4 start x ->Yj3w start head(cut+1+1) ->forall pc u(b:word 8),let site:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz site ->eval site Yar=Some(ValWord(w2w b)) ->evaluate(Yz,site)=(None,u) ->Yj y=Yj u ->Yj4M(w2n b)=false ->YrB(w2n b)=false -> ~Yj5a b ->w2n b<>64 ->YZ site ->YeD site -> (forall ev,YF site ev ->YMF(memory site)ev=true) ->List.In(w2n b)Yj5g ->~(160<=w2n b<=164) ->w2n b<>93 ->w2n b<>71 ->cut+1<=clock u ->~(w2n b=49 \/w2n b=63 \/w2n b=59) ->w2n b<>60 ->w2n b<>84 ->forall j,source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 site b ->Ysv(dec_clock x)y j ->List.In(w2n b)[240;241;242;245] ->forall ev rec tail root stack,YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaE x ev rec ->Yad x ev -> (qbb site ev rec u \/YYz start site site u ev rec tail cut) ->YHq site u ev rec.
Theorem YjSC input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YjSB start cut ->Yj6K start cut.
Proof.
intros D start U P Rest.
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
destruct(classic(w2n b=244 \/w2n b=250))as[Op|OtherOp].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _ ev rec tail root stack Chain Nest Ex Bf Result).
cbn[List.In]in Kind|-*;intuition. }
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(RM&Floor&_&_&AW&Core&_).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log _ msg fence first(Yoz bs pl rows n bo arr tx log _ msg fence first site(dec_clock x)eq_refl AW)(proj1 X))as(_&Links&W1&W2).
pose proof RM as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Ygw site _ _ _ _ _ _ _ _ _ _ _ _ RM Core)as Handles.
assert(Ba:Yad site ev)by(change(Yad(Yj site)ev);exact Bf).
exact(YjSA tail root stack input ctxt s0 k cut site u(w2n b)ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Call ltac:(lia)Op Fetch Fe Gap(proj1 X)Ba Arena RM(conj Floor(conj Order Handles))Links W1 W2 Copy(YRT site ev rec(proj1(proj1(proj2 X)))) (conj(proj1 Chain)(conj(proj1(proj2 Chain))(Yhj x site ev rec _ eq_refl(proj2(proj2 Chain)))))Nest).
Qed.
End Qczq.
Module Qczr.
Import Qcbm Qcbn Qft Qcbo QiM QcZw Qq7 Qqi Qcc4 QhO Qdl QI8 Qas QhH QdM QaF QbJ QbD Qah QaE Qpf QQ Qbu Qac Qai QJ Qd3 Qlp Qcc5 Qcc6 Qcbp Qk4 QIa QfJ Qux Qfb Qey QN QG Qaw QcKD QbVo Qzq QdZ QaV QccR QccS QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl QeK Qas QT QhH QdM Qan QaF Qap QbD Qah QaE Qfp QdJ QQ QbF Qac Qai QJ Qab Qd3 QcV2 QcL3 QfJ Qux Qfb QcUw QcVG QcUz QcLK Qey QN SiteTracker QG Qaz QaT Qcp.
Import QcVJ Qccd Qcce Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcao Qar QkF QuM.
Theorem YjSD op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcA bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->forall pre,evaluate(YeM op,h)=(None,pre) ->Yav pre.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnF s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yij8 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yvk start s lower M(Qaw.Yaa _ _ _ D)U Pair Site ltac:(lia))as Arena.
assert(Ah:YZ h)by(change(YZ(Yj h));rewrite E;exact Arena).
pose proof(YihC tag input ctxt s0 k lower s t h z op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Fr Gap(proj1 X)Buf Ah Arena Incl Room(pinned_frame tag s h bs pl rows n bo arr tx log buf msg fence first ws kb O ltac:(lia)ltac:(lia)E Pin) (conj Gh(Yo8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(fun b len H=>or_introl H))as Prefix.
intros pre Eval;destruct(Prefix pre None Eval Logic.I)as(_&_& ((_&Links) &_) &_);exact Links.
Qed.
End Qczr.
Module Qczs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBV QZ QT QpT QU Qaa Qap QaK Qcf QV1 QFJ QCM Qbo QbOP Qj7 Qs4 QQ QvE Qac QJ Qaj Qmx QN Qkh Qak QaA Qaq.
Import QAB Qbf Qgu QpI Qfz SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Q68 QbcH.
Lemma YjSE ev rec off i:YH ev ->w2n rec+104<=w2n ev ->off<=96 ->i<=216 -> (rec+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Loc I E;apply(f_equal(@w2n 64))in E.
change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YjSF {F} off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Yl z rec off=Yl x rec off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yl;apply Keep;intros i In.
apply(YjSE ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.
Lemma YjSG {F} off(s t o:state 64 F)ev rec stmt r bound:Yjk YGL bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s -> (forall site f args,bound f=true ->YfYR f=false ->YJ site f args ->Yhc stmt s(Y3X rec off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Y3X rec off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yl x rec off=Yl s rec off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(YqP o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(YqP o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YFY bound f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfYR f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
unfold YfYR in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YX5 _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
exact(proj2(YgXl _ s ev rec(rec+n2w off)%w _ M Fe Gap(or_introl(ex_intro _ off(conj Loc eq_refl)))site f args Stack Here x p ls rt r0 z At(conj(proj1(proj1 Ix))Slot)Enter Body Fl)).
+apply bool_decide_spec in Credit;subst f.
split;[exact(Yfxw _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHt(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YjSE ev rec off i Fe Gap Loc);cbn in I;intuition lia.
}
refine(Yeu5 stmt s Q Same(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(YdJ _(Yb3 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(conj(YfyA x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YjSF off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yl.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply(YjSE ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.
Lemma YjSH {F} off(s t o:state 64 F)ev rec stmt r: (stmt=YAh \/stmt=YCZ) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->Yl t rec off=Yl s rec off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yjk YGL YfYR stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YjSG off s t o ev rec stmt r YfYR Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
End Qczs.
Module Qczt.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaB QuM Q3c QbgS QcA QzG Qji QZ QT QmC QU Qb1 Qap Qft QGj QaV QCw QFJ QCM QRF Qbo QbOP Qj7 Qql QaM QQ Qf2 Qbc Qac QcOJ QJ Qab Qaj QN Qkh QSe QcL.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qczs Qcpf Qczk Qczn QbcH Qbed Qbe7.
Definition retained(e t:S)rec:=forall i,i=72 \/i=80 ->Yl t rec i=Yl e rec i.
Lemma YjSI(e t:S)ev rec op r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall pre rr,evaluate(YeM op,e)=(rr,pre) ->YaX rr ->rjbL e ev rec pre/\retained e pre rec) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YBm en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeM op,e)=(None,pre) ->caller_path Yb8 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFe v en -> (YgeM v ev ->Ygd0 en ev) ->(exists rv,r=Some(panSem.Return rv)) ->YHq en mid ev rec) ->YHq e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec).
Proof.
intros Op M Fe Gap Prefix Ready Run Fl Success.
assert(Local:YaE t ev rec ->retained e t rec ->YHq e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ intros St W;split;[split;[exact W|intros Bad;exfalso;exact(Bad(proj1(proj1 St)))]|auto]. }
set(p:=Yh(Yax op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb8 nil p=Some tgt/\ tgt=Seq(If Yy0 reject pay)QGj.after_started/\ QcL.falls_through(If Yy0 reject pay)=true/\ (reject=YAh \/reject=YCZ) /\(pay=cc_pay \/pay=Yvi)).
{ unfold p;destruct Op as[->| ->].
- exists YLX,YCZ,Yvi;destruct Y41 as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YL0,YAh,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeM op,e)=(r,t) \/exists u last,caller_path Yb8 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YDG _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaX r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(Local(proj1 B)Pointer)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:retained e u rec).
{ intros i I;unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact(Slot i I). }
assert(Done:YaE last ev rec ->retained u last rec ->YHq e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ intros St W;apply Local;[exact(YeG last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last);exact(eq_trans(W i I)(K i I)). }
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If Yy0 reject pay,u)=(None,m) /\ evaluate(QGj.after_started,m)=(r,last)) \/exists err,evaluate(If Yy0 reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaG _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:YaE m ev rec ->retained u m rec ->YHq e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ intros St Same;apply Done.
- exact(proj1(YOV m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)).
- intros i I;assert(Small:i<=96)by lia;transitivity(Yl m rec i);[|exact(Same i I)].
exact(YgXm _ m last ev rec 1 _ started_tail_checked Mm Fe Gap St TailRun Flow(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
apply Tail.
2:{ intros i I;exact(YjSH i u m e ev rec _ None Kr Mu Fe Gap ltac:(lia)Q IfRun Logic.I). }
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfxq u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(Yfy1 u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(YgeN pay _ _ _ _ ev Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses&Fits).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y2x m last _ Hs TailRun)as(v& ->).
split;[|intros err Bad;discriminate Bad].
change(YHq e(Yj t)ev rec).
rewrite Exit,(QGj.started_skip m last v Hs TailRun).
change(YHq e(Yj m)ev rec);rewrite SFm.
pose proof(Success en mid Inner Ien(Y3o _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data))Call pre u tgt Exec Path Data MGen Addresses Fits(ex_intro _ v eq_refl))as Pub.
split;[|exact(proj2 Pub)].
intros i I;transitivity(Yl en rec i);[apply(proj1 Pub);exact I|].
unfold Yl;rewrite(f_equal fst MGen:memory en=memory u);exact(K i I).
*destruct(YjS1 en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_& (St&_) &Words).
apply Tail;[exact(YeG mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+apply Done.
2:{ intros i I;exact(YjSH i u last e ev rec _ _ Kr Mu Fe Gap ltac:(lia) (conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl). }
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfxr u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(Yfy2 u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj last=Yj mid).
{ destruct Kp as[->| ->];[exact(YfYH _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfYU _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YjS8 en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)as((St&_) &Words).
apply Done;[exact(YeG mid last ev rec(f_equal(@Yx HostMemory.HostMemory)SF)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
Qed.
End Qczt.
Module Qczu.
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
Import QbeA Qb1 Qap QQ QJ Qab QN QG Qlk Qar Qbwb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbe9 Qbdv Q18 Qbe7 Qbwk Qbdr QEF Qcpf QbJ Qbu.
Import Qbx3 QbgU QbgV Qai QbgS.
Lemma YjSJ input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YBm s ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc s ev rec ->Ygd0 s ev ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YHq s t ev rec.
Proof.
intros D R M Arena Fr Gap St Rows U P Time Chain N Log Fits Run.
pose proof(Ygis s s t ev rec tail root stack M Arena eq_refl Fr Gap St Chain N Log Rows Run)as Entry.
destruct(Ygiu input ctxt s0 k lower s t ev rec tail root stack D U P Time Run R Fr Gap Log Entry)as(child&cr&msg& (_&Cur&_) &_& (_&Words&_) &_&_&_&_&Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+rewrite Cur in Lookup;injection Lookup as<-;exact(Out Fits).
+exact(proj1(YhG7 input ctxt s0 k lower s t ev rec D R M Arena Fr Gap St Rows U P Time Run)fresh Lookup).
Qed.
End Qczu.
Module Qczv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QbZ1 QbWz QT QaF Qap Qft QaM QQ QbF Qbc Qac Qai QJ Qab QY QN QG Qbwb Qbwp Qbwe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbwo Qbwg Qbwk Qb1 Qbu Qbf1 Qfp.
Import BBCopy QZ QT Qap Qft QbD QQ QJ QN Qar.
Import Qql Qczj Qcpf QEF Q18 QbcH QbJ Qbe9.
Import Qczl Qczm Qbo Qa2 Qgp Qhh Qih.
Import Qczt Qczu QcOJ QaV QuM Qbed QaM QzG Qf2.
Lemma YjSK input ctxt s0 k lower(a:S)op ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=241 \/op=242) ->mapped a ->Yad a ev ->YZ a ->YeD a ->YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc a ev rec -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->QcOJ.paid_ready h(Yax op)) -> (forall h t rv,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->forall v tgt,caller_path Yb8 tgt v(Yh(Yax op))h ->YgeM v ev) -> (forall h pre r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(YeM op,h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88)) ->YjS3 a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev&Cur&Chain)Nest Log Ready Fit Prefix.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Body:forall h t r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->lower<=clock t ->YHq a t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ intros h t r R Eq Run Fl Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
assert(Step:YHq h t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaE t ev rec)).
{ refine(YjSI h t ev rec op r Kind Mh Fr Gap _(Ready h R Eq t r Run Fl)Run Fl _).
- intros pre rr E L;destruct(Prefix h pre rr R Eq E L)as(I&W&_).
split;[exact I|];intros i J;transitivity(Yl a rec i);[apply W;lia|].
exact(eq_sym(f_equal(fun z=>Yl z rec i)Eq)).
- intros en mid Inner((St&Obs) &_&Ga)Rows E pre v tgt Exec Path Data Same Addr Output(rv& ->).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ R Inner))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Inner Run E)as Le.
refine(YjSJ input ctxt s0 k lower en mid ev rec tail root stack D Hit(path_mapped _ _ _ _ Mh Inner)Ga Fr Gap St Rows U P ltac:(lia)_ Nest _(Output(Fit h t rv R Eq Run v tgt Path))E).
+refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YqU a en ev rec _ _ Chain(proj1(Yra _ _ _ _ _ Nest))).
intros p I;rewrite(Obs p I);exact(f_equal(fun z=>memory z p)Eq).
+intros l Cell;apply Log.
rewrite<-(proj2(proj2(Prefix h pre None R Eq Exec Logic.I))eq_refl).
unfold Yl;rewrite(f_equal fst Data:memory pre=memory v),<-(f_equal fst Same:memory en=memory v);exact Cell. }
split;[|exact(proj2 Step)].
split;[|exact(proj2(proj1 Step))].
intros i I;rewrite(proj1(proj1 Step)i I);exact(f_equal(fun z=>Yl z rec i)Eq). }
split.
- intros h t rv R Eq Run Time;exact(proj1(Body h t _ R Eq Run Logic.I Time)).
- intros h t err R Eq Run Time;destruct(Body h t _ R Eq Run eq_refl Time)as((W&_) &K).
destruct(K err eq_refl)as((A&C&Empty&_) &_);exact(conj A(conj C(conj Empty W))).
Qed.
End Qczv.
Module Qczw.
Import QaV.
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
Import HostMemory.
Import QuM QbgK Qdl Qb2 QZ QT QdM QaF QcNf QaG Qft QbD Qah Qbo Qpf QQ QbF Qbu Qbc Qac QcOJ Qai QJ Qab QcRD QcVh QcVi QcVq QcPO QcPD Q4P QcRE QEI QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qczv Qczl Qcpf Qcaq Qcp QbeZ Qbej Q18 QEF QbJ BBCopy QuM Qql QaG Qbl QbeT.
Lemma YjSL input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->YaC a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yar=Some(ValWord(n2w op)) ->YeD a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->YgeE op h ev/\ (forall z,evaluate(before_mark Ysz(Yh(Yax op)),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32) /\ (forall pre rr,evaluate(YeM op,h)=(rr,pre) ->YaX rr ->rjbL h ev rec pre/\record_words a pre rec/\ (rr=None ->Yl pre ev 88=Yl a ev 88) /\ (rr=None ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yav pre))) ->YHq a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->forall final res,evaluate(Yh(Yax op),e)=(res,final) ->Yah res ->QcOJ.paid_ready e(Yax op)).
{ intros e Rl Fe final res RunEnd FlowEnd pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Prefixes e Rl Fe)as(_&_&Pre).
destruct(Pre pre None Prefix Logic.I)as(_&_&_&LinksPre).
destruct(YihE input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix(LinksPre eq_refl final res RunEnd FlowEnd))as(Tables&Journal&Key).
exact(Y0B e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
refine(YjS4 op a u ev rec lower _ Fetch M Fr Gap _ Body Low).
- destruct Op as[->| ->];cbn[List.In];tauto.
- refine(YjSK input ctxt s0 k lower a op ev rec tail root stack D U P Site Op M Pb Arena Copy Chain Nest(YRT a ev rec(proj1(proj1(proj2 X))))Ready _ _).
+intros h t rv R H Run v tgt Path.
destruct(Prefixes h R H)as(Sender&Watch&_).
pose proof(path_mapped _ _ _ _ M R)as Mh.
refine(Yged op h t v ev rv tgt Op Mh Fr _ _ _ _ Run Watch Path _).
*change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Ex)).
*change(Yad(Yj h)ev);rewrite H;exact Pb.
*change(YZ(Yj h));rewrite H;exact Arena.
*change(YeD(Yj h));rewrite H;exact Copy.
*intros next;exact(YgeF op h next v ev rec tgt Op(proj1 Mh)Fr Gap Sender).
+intros h pre r R H E Fl.
destruct(proj2(proj2(Prefixes h R H))pre r E Fl)as(I&W&K&_).
exact(conj I(conj W K)).
Qed.
End Qczw.
Module Qczx.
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
Import Parameters.
Import SourceSemantics.
Import QN Qql QEF Qaj Qap Qaa Qcf Qbo QJ QG QT QQ QjM Qaq QbK QBV QtB Qfx Qac Qfa QbcH QyE Qkh Qbf QAB QO8 Qak QrZ Qco Qbv Qf2 Qmx Qg0 Qli Qi9 QrV QAb Qhq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QuM QzG QBV QT Qaa Qap Qcf Qft QV1 QCM Qbo QtB QbOP QJg Qql QAB QQ QjM Qfx Qac Q3r Qaq QJ QbK QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcPC Qczc QcVs QuM QzG.
Import QKv Qbl.
Lemma YjSM(stmt:prog 64) (start e y o:state 64 HostMemory.HostMemory)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YiVW(YeM op)e o ev rec site f args) -> (stmt=YeM op \/stmt=before_mark sender_site(YeM op)) ->YjRY o ev rec e ->evaluate(stmt,e)=(r,y) ->YaX r ->YjRY o ev rec y.
Proof.
intros Op Cs Root M Fe Gap Writers Choice Ie Run Flow.
assert(Check:Yjk Yns(effect_function(YiEv op)5)stmt=true).
{ destruct Choice as[->| ->];destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked|vm_compute;reflexivity|vm_compute;reflexivity]. }
assert(Lift:forall site f args x,reached stmt e site x ->YJ site f args ->exists site',reached(YeM op)e site' x/\YJ site' f args).
{ intros site f args x At Here;destruct Choice as[->| ->];[exists site;auto|].
exact(Yg4 sender_site _ _ _ _ _ _ _ _(reached_root _ _)At Here). }
set(Q:=YjRY o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Wr:forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YcR stmt e Q site f args).
{ intros site f args W Ne H x p ls rt r0 z At Ix Enter Body Fl.
destruct(Lift site f args x At H)as(node&Full&Here).
destruct(Writers node f args W Ne Here x p ls rt r0 z Full(proj1 Ix)Enter Body Fl)as(Post&Keep).
refine(YjRZ x z o ev rec Fe Gap Ix Post _).
intros q Low _ _ _;exact(Keep q Low). }
refine(YCA _ e Q T _(Yqm _ _ Q T(YiEv op)_ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here.
destruct(YsO f)eqn:Base.
2:{ pose proof Base as FalseBase.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YEm f=true)in B||change(cc_bnd f=true)in B;unfold YEm,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
+assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here).
+assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here).
+exact(Wr site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
+exact(Wr site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
+intros x p ls rt r0 z At Ix Enter Body Fl.
refine(YjRZ x z o ev rec Fe Gap Ix(Yfxv _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)_).
intros addr Low _ _ Case.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
apply(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx) (proj1(proj1(proj1(proj1(proj1 Ix)))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct Case as[Lo| ->];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
intros x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Words&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
assert(Step:YcN f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YgXl _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(YiVj x ev rec 88 Fe Gap Sx eq_refl)as(K&_&_&_&_&Apart&_).
exact(proj2(proj2(YD9 _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Writer].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(YjRZ x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yq by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Wr site f args(or_introl Writer)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Lift site _ args x At Here)as(node&Full&Hr).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root Full Hr)as(site' &Root' &Here').
refine(YjRZ x z o ev rec Fe Gap Ix(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YJ]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qczx.
Module Qczy.
Import QaV.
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
Import HostMemory.
Import QuM QbgK Qdl QkC Qb2 QZ QT QdM QaF QcNf QaG Qft QbD Qah Qbo Qpf QQ QbF Qbu Qbc Qac QcOJ Qai QJ Qab QcRD QcVh QcVi QcVq QcPO QcPD Q4P QcRE QEI QY QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qczv Qczl Qcpf Qcaq Qcp Q18 QEF QbJ BBCopy QuM Qql QaG Qbl QbeT.
Import QKv QkC QcA Qaa Qczw QWj Qczx Qczc.
Lemma YjSN input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->YaC a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yar=Some(ValWord(n2w op)) ->YeD a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a -> (forall z,evaluate(before_mark Ysz(Yh(Yax op)),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32) /\ (forall pre,evaluate(YeM op,h)=(None,pre) ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yav pre)) ->YHq a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(YjSL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;destruct(Prefixes h Hit Eq)as(Watch&Reg).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:forall q pre r,(q=YeM op \/q=before_mark sender_site(YeM op)) ->evaluate(q,h)=(r,pre) ->YaX r ->YjRY h ev rec pre).
{ intros q pre r Choice Run Flow.
refine(YjSM q start h pre h op ev rec r Op(proj1 M0) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap _ Choice _ Run Flow).
2:{ change(YjRY(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here.
exact(YiVc h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here). }
refine(conj _(conj Watch _)).
- intros site x args p ls rt val z Path Mark Here Enter Body'.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfS _ _ _ _ _ Path)as(y&Exec&EqY).
pose proof(proj1(Inv _ y None(or_intror eq_refl)Exec Logic.I))as Iy.
pose proof(rjbL_data h y x ev rec(eq_sym EqY)Iy)as Ix.
destruct(YiVc h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "get_account")args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate)Here x p ls rt _ z At Ix Enter Body' Logic.I)as(_&K).
unfold Yl;apply K;destruct Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros pre r Run Flow.
destruct(Inv _ pre r(or_introl eq_refl)Run Flow)as(L&Words&Slot);refine(conj L(conj _(conj _ _))).
+intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yl x rec i)Eq).
+intros _;rewrite Slot;exact(f_equal(fun x=>Yl x ev 88)Eq).
+intros ->;exact(Reg pre Run).
Qed.
End Qczy.
Module Qczz.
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
Import Parameters.
Import SourceSemantics.
Import QN Qql QEF QZ Qaj Qap Qaa Qcf Qbo QJ QG QT QQ QjM Qaq QbK QBV QtB Qfx Qac Qfa QbcH QyE Qkh Qbf QAB QO8 Qak QrZ Qco Qbv Qf2 Qmx Qg0 Qli.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QuM QBV QZ QT Qaa Qap Qcf Qft QV1 QCM Qbo QtB QbOP QJg Qql QAB QQ QjM Qfx Qac Q3r Qaq QJ QbK QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcPC Qczc QcVs QuM.
Import Qbl.
Import Qcze QbeT.
Definition YjSO op f:=YiEv op f&&negb(bool_decide(f=strlit "extend_memory")).
Theorem YjSP(start e y o:S)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YcR(YeM op)e(YjRe o ev rec)site f args) ->YjRe o ev rec e ->evaluate(before_mark Ysz(YeM op),e)=(r,y) ->YaX r ->YjRe o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRe o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(YjRf o x z ev rec E)).
assert(Check:Yjk Yns(effect_function(YjSO op)5)(before_mark Ysz(YeM op))=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(YCA _ e Q T _(Yqm _ _ Q T(YjSO op)_ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcN f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(K:Yna ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:YvG x ev(ev+n2w 32)%w).
{ pose proof Sx as((_&_&_&base&sp&cap&fp&top&Lb&_&Lc&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as<-;rewrite Lc in Hc;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YD9 _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B&Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
destruct(YsO f)eqn:Base.
2:{ assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ clear -Kind B Base;destruct Kind as[->| ->];change(YEm f=true)in B||change(cc_bnd f=true)in B;unfold YEm,cc_bnd in B;rewrite Base in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- exact(reader_invocation _ e Q(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- exact(reader_invocation _ e Q(strlit "u256_lt")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' _ args(or_intror(or_introl eq_refl))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' _ args(or_intror(or_intror(conj Op1 eq_refl)))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- split;[exact(Yfxv _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Live Enter Body Fl)|].
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
transitivity(Yl x ev 32);[|exact Log].
unfold Yl.
apply(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ transitivity(Yl x ev 32);[apply Mem;left;rewrite Yq by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' f args(or_introl Wr)Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YjRg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qczz.
Module Qd00.
Import QaV.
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
Import HostMemory.
Import QuM QbgK Qdl Qb2 QZ QT QdM QaF QcNf Qft QbD Qah Qpf QQ QbF Qbu Qbc Qac QcOJ Qai QJ Qab QcRD QcVh QcVi QcVq QcPO QcPD Q4P QcRE QEI QY QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qczv Qczl Qcpf Qcaq Qcp Q18 QEF QbJ BBCopy QuM Qbl QbeT.
Import Qaa Qczw QWj Qczx Qczc Qczy Qczz Qcze Qbea.
Lemma YjSQ input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->YaC a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yar=Some(ValWord(n2w op)) ->YeD a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a -> (forall pre,evaluate(YeM op,h)=(None,pre) ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yav pre)) ->YHq a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(YjSN input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;split;[|exact(Prefixes h Hit Eq)].
intros z Run.
assert(Cut:before_mark Ysz(YeM op)=before_mark Ysz(Yh(Yax op)))by(apply YgeG;destruct Op as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Run.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:YjRe h ev rec z).
{ refine(YjSP start h z h op ev rec None Op(proj1 M0) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap _ _ Run Logic.I).
2:{ change(YjRe(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv y At(I&Len)Enter Eval Good.
destruct(YiVc h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here x p ls rt rv y At I Enter Eval Good)as(Post&Keep).
split;[exact Post|];transitivity(Yl x ev 32);[|exact Len].
unfold Yl;apply Keep;destruct Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St&_) &_) &Len);exact(conj(proj1(proj1 St))Len).
Qed.
End Qd00.
Module Qd01.
Import Qcbm Qcbn Qcbo QcZw Qq7 Qqi QhO Qdl QI8 Qas QdM QaF QbJ QbD Qah QaE Qpf QQ Qbu Qai QJ Qlp Qcbp Qk4 QIa QfJ Qux Qey QN QG Qaw Qzq QdZ QcZt QkD Qlj QcG QaD Qdv Qb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl Qas QT QdM Qan QaF Qap QbD Qah QaE Qfp QdJ QQ QbF Qai QJ Qab QfJ Qux Qey QN SiteTracker QG Qaz QaT Qcp.
Import Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcao QkF.
Import Qczr Qd00 Qcpf BBCopy.
Theorem YjSR op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcA bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->G s ->YeD s ->YHq s t ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl Reg Copy.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yvk start s lower M(Qaw.Yaa _ _ _ D)U Pair Site ltac:(lia))as Arena.
refine(YjSQ input ctxt s0 k lower s t op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U Pair Site Run Time Kind Nest X Arena Lay Child W1 W2 Buf(proj1 L)Target Chain(proj1 Journal)Fetch Copy _).
intros h At E pre Exec z r Body Flow.
exact(YjSD op input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet stop owns chosen D Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s h E Reg)pre Exec).
Qed.
End Qd01.
