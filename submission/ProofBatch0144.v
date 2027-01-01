From Candidate Require Import ProofBatch0087 ProofBatch0055 ProofBatch0056 ProofBatch0077 ProofBatch0088 ProofBatch0075 ProofBatch0054 ProofBatch0037 ProofBatch0057 ProofBatch0081 ProofBatch0072 ProofBatch0045 ProofBatch0063 ProofBatch0064 ProofBatch0059 ProofBatch0068 ProofBatch0047 ProofBatch0039 ProofBatch0029 ProofBatch0058 ProofBatch0036 ProofBatch0046 ProofBatch0069 ProofBatch0070 ProofBatch0061 ProofBatch0053 ProofBatch0025 ProofBatch0034 ProofBatch0022 ProofBatch0028 ProofBatch0038 ProofBatch0049 ProofBatch0014 ProofBatch0000 ProofBatch0066 ProofBatch0052 ProofBatch0023 ProofBatch0013 ProofBatch0001 ProofBatch0004 ProofBatch0006 ProofBatch0073 ProofBatch0051 ProofBatch0032 ProofBatch0071 ProofBatch0067 ProofBatch0074 ProofBatch0019 ProofBatch0076 ProofBatch0079 ProofBatch0078 ProofBatch0080 ProofBatch0060 ProofBatch0040 ProofBatch0086 ProofBatch0044 ProofBatch0084 ProofBatch0003 ProofBatch0089 ProofBatch0082 ProofBatch0116 ProofBatch0021 ProofBatch0035 ProofBatch0026 ProofBatch0007 ProofBatch0043 ProofBatch0065 ProofBatch0083 ProofBatch0020 ProofBatch0005 ProofBatch0011 ProofBatch0008 ProofBatch0012 ProofBatch0010 ProofBatch0062 ProofBatch0042 ProofBatch0024 ProofBatch0002 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0018 ProofBatch0085 ProofBatch0009 ProofBatch0050 ProofBatch0101 ProofBatch0117 ProofBatch0143 ProofBatch0125 ProofBatch0091 ProofBatch0090 ProofBatch0017 ProofBatch0092 ProofBatch0118 ProofBatch0130 ProofBatch0136 ProofBatch0142 ProofBatch0128 ProofBatch0126 ProofBatch0138 ProofBatch0134 ProofBatch0135 ProofBatch0103 ProofBatch0104 ProofBatch0139 ProofBatch0124 ProofBatch0105 ProofBatch0114 ProofBatch0119 ProofBatch0115 ProofBatch0132 ProofBatch0133 ProofBatch0123 ProofBatch0122 ProofBatch0095 ProofBatch0113 ProofBatch0107 ProofBatch0106 ProofBatch0121 ProofBatch0093 ProofBatch0120 ProofBatch0127 ProofBatch0099 ProofBatch0129 ProofBatch0100 ProofBatch0098 ProofBatch0097 ProofBatch0131 ProofBatch0102 ProofBatch0111 ProofBatch0137 ProofBatch0096 ProofBatch0141 ProofBatch0108 ProofBatch0094.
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
Module Qcxs.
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
Import QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP Qf2 QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QgV QmJ QbCU QbCY QbCX QbCh QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QdB QqP Qb2s Qadp Qgb QvB QdL QfR Qqm QU2 QDC QRI Qwf QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QbF7 QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT QbY Qfw Qa3 Qoa QLu QIL Q0h QaR Qa4 QLT QCI Qmk MessageFields QG5 QbZ QSV QbM Qbq Qg7 QSK QGD Qagi QbKM QfG QaCn Qhf QhS QaMl Qah QWM Qaqw QbKO Q7L QaT QsC QDU QbIU Qhx ProtectedGlobal Qau Qa8 Qgv QcB QHR Qas QcDL QaX Qo3 Qrl Qit Qao Qex QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QwC QaP Qo7 Qbb QpC CoreSites3 Qko QbL QDL Q6N Qe7 QiP Qai Qc7 Qbs QTe Qdu Qaj QfZ Qbc QcZ QxB QU QrD QeL SiteTracker QJ QUN QaM QpN QlD QT QQ Qac QN Qab QG QkC QY Q7C Qcf Qcxh Qcxf QV7 Qcxk Qcxl Qqf Qcxr QcEe QcDI QcF Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition YLQ(key:word 64):word 64->N->Prop:=fun b len=>b=key/\len=24.
Definition loop_readers:=Eval vm_compute in Nat.iter 14 call_step(List.nodup mlstring_eq_dec(List.filter(arithmetic_reader 8)(ep_callees YgP))).
Lemma YjPm:forallb(YaF wide_body(in_list loop_readers))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_callees_split:forallb(fun f=>negb(arithmetic_reader 8 f) ||in_list loop_readers f)(ep_callees YgP)=true.
Proof. vm_compute;reflexivity. Qed.
Example loop_pure_phrases:forallb(fun p=>negb(Yme p) ||excludes_site wide_body(in_list[])p)(ep_subs YgP)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPn {F}(e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_validate_authorization_checks)e q u ->setter_mark q=true ->False.
Proof.
intros C At Tq;refine(absent YjPe setter_mark(Yh guestFn_validate_authorization_checks)e q u YjPf _ C At Tq);vm_compute;reflexivity.
Qed.
  Definition YjPo(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)q(u:S0):= (exists mid ls rt,reached YgP head YR7 mid/\QJ.entry_call mid(strlit "warm_address")[Var Local(strlit "rec")](Yh guestFn_warm_address)ls rt/\ YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns mid/\q=Yh guestFn_warm_address/\u=set_locals ls(dec_clock mid)) \/ (Yzn q=true/\exists Ext K1,YPF Ext K1 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u) \/ (exists key,(q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) /\key_words key/\YPF(YLQ key)(YLQ key)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\Ya u(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya u(strlit "code")ptr/\Ya u(strlit "code_len")clen)).
Theorem YjJE input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)(cut:N)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached YgP head q u ->cut<=clock u+1 ->wide_body q=true ->YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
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
destruct(YjOK wide_body YfJ6 YjOQ YgP head J cut Yhhs(fun f=>arithmetic_reader 8 f)Mh Same)with(q:=q)(u:=u)as[(Lq&_)|[(a&v&Hit&Lex&Cv&Jv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Jv&In)]].
- intros a s o t Hit Lex Ev Flow Late Js;unfold Yhhs in Hit;apply orb_true_iff in Hit as[Bound|Pure].
+pose proof(Yhht a(Qcf.lreach_sub _ _ _ _ Lex)Bound)as ->.
exact(Yhjy input ctxt s0 k head depth after entry child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bs pl rows n bo arr tx log buf fence first st bs wsF nib log initial cut D dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 U P dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_sub0 dc_frame0 OwnBs OwnTx Own Pre dc_arr0 dc_floor0 dc_written0 Ord OwnKb dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 OwnLog dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0(fun hs Lh p0 u0 R=>dc_journal0 p0 u0(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Lh)R))dc_has_written0 dc_has_second0 Dist dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 s o t Lex Ev Flow Late Js).
+pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))as Ms;destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&Bm&_).
exact(Same s t Ms(YdD no_reads YhH a Pure s t o(proj1 Ms)Ev)Dm Bm Js).
- intros a f xs v b ls rt o t Read Lex Here Enter call Ev Flow Late Jc.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))as Mv.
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
- pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))as Mv.
unfold Yhhs in Hit;apply orb_true_iff in Hit as[Bound|Pure].
2:{ exfalso.
pose proof(proj1(forallb_forall _ _)loop_pure_phrases a(Qcf.lreach_sub _ _ _ _ Lex))as Calm;cbv beta in Calm;rewrite Pure in Calm;cbn[negb orb]in Calm.
exact(absent[]wide_body a v q u(YjPj _)Calm(proj1 Mv)In Wide). }
pose proof(Yhht a(Qcf.lreach_sub _ _ _ _ Lex)Bound)as ->.
destruct(selection_sites input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial cut v q u D U P Ctx Lex Jv In Cut Wide)as[Warm|[(env&key&Renv&Ka&Fit&Jenv&KR&In1)|(m&key&Lm&Ka&Fit&Jm&In1)]].
+left;exact Warm.
+right;left.
pose proof(path_mapped _ _ _ _ Mh Renv)as Menv.
destruct(YjPi q Wide)as[Sq|Tq];[|exfalso;exact(YjPn env q u(proj1 Menv)In1 Tq)].
split;[exact Sq|exists(fun _ _=>False),(YLQ key)].
refine(YjOq(fun _ _=>False)(YLQ key)input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut env q u D U P Ctx Renv Ka _ _(conj Jenv KR)In1 Cut Sq).
*destruct Fit as(F1&_);lia.
*intros x W0;exists key,24;split;[split;reflexivity|exact(proj2 Fit x W0)].
+destruct(YjPl(YLQ key)input ctxt s0 k depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key cut m q u D U P Ctx Lm Ka)as[(Sq&K1&Pu)|(Which&Rq&Pu&Addr&Code)].
*destruct Fit as(F1&_);lia.
*intros x W0;exists key,24;split;[split;reflexivity|exact(proj2 Fit x W0)].
*exact Jm.
*exact In1.
*exact Cut.
*exact Wide.
*right;left;split;[exact Sq|exists(YLQ key),K1;exact Pu].
*right;right;exists key;exact(conj Which(conj Fit(conj Pu(conj Addr Code)))).
- exfalso.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))as Mv.
pose proof(proj1(forallb_forall _ _)loop_callees_split f(YdqW YgP a f xs(Qcf.lreach_sub _ _ _ _ Lex)Here))as Calm;cbv beta in Calm;rewrite Hit in Calm;cbn[negb orb]in Calm.
exact(absent loop_readers wide_body b(set_locals ls(dec_clock v))q u YjPm(YeP _ _ YjPm v f xs b ls rt(proj1 Mv)Enter Calm)(proj1 Mv)In Wide).
Qed.
End Qcxs.
Module Qcxt.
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
Import QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel QHc LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Qzk QvO QF5 Qb0j QgV QmJ QbCU QbCY QbCX QbCh QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QqP Qb2s Qadp Qgb QvB QdL QfR Qqm QU2 QDC QRI Qwf QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT QbY Qfw Qa3 Qoa QLu QIL Q0h QaR Qa4 QLT QCI Qmk MessageFields QG5 QbZ QSV QbM Qbq QbA6 Qos Qg7 QSK QGD Qagi QbKM QfG QaCn Qhf QhS QaMl QWM Qaqw QbKO Q7L QsC QDU QbIU Qhx ProtectedGlobal Qgv QcB QHR QcDL QaX Qo3 Qrl Qit Qao Qex FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QwC QaP Qo7 Qbb QpC CoreSites3 Qko QbL QDL Q6N Qe7 QiP Qc7 Qbs Qdu QrD QeL QaM QpN QlD QkC QbIl QbLM QxB Q8c Qcf SiteTracker Qas Qau Qa8 QaT QQ QG QJ QY Qab Qac QU QT QN QdB QcSi Qcxf QV7 Qcxk Qcxi Qcxs Qcxe QUN QbLN QbIh Q14 QcF Qkf QTe Qbg Qr1 Qdg Qaj QaH QaQ Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example wide_gate_checks:forallb(cut_entry Yfpw wide_body Yfpy)(functions guestAst)=true/\Yfu Yfpw wide_body Yfpy YcA=true/\wide_body Ykc=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjPp {F}(en u:state 64 F)q:panSem.code en=Yi ->reached YcA en q u ->wide_body q=true ->exists gate,lreach YcA en Ykc gate/\reached Ykc gate q u.
Proof.
intros C At Wide;destruct wide_gate_checks as(Closed&Init&NotGate);destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
assert(Only:forall p s,reached YcA en p s ->Yfpw p=true ->p=Ykc/\lreach YcA en p s).
{ intros p s Rp On;pose proof(Yfhg Yfpw en s p Lex C Rp On)as Path.
assert(InQ:In p(filter Yfpw(subs YcA)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exact(conj eq_refl Path). }
assert(Bad:Yfu Yfpw wide_body Yfpy q=false).
{ assert(K:Yfpw q=false).
{ destruct(Yfpw q)eqn:K;[|reflexivity];destruct(Only q u At K)as(Eq&_);rewrite Eq in Wide;rewrite Wide in NotGate;discriminate NotGate. }
destruct q;cbn[Yfu];rewrite K,Wide;reflexivity. }
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad At)as(p&gate&On&Pre&Post).
destruct(Only p gate Pre On)as(-> &Path);exists gate;exact(conj Path Post).
Qed.
Definition YjPq:=match Ykc with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YjPr:=match YjPq with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YjPs:=match YjPr with Dec _ _ _ p=>p|_=>panLang.Skip end.
Example gate_shape1:Ykc=Dec(strlit "auths")One(YfjI 144)YjPq.
Proof. reflexivity. Qed.
Example gate_shape2:YjPq=Dec(strlit "n")One(YfjI 152)YjPr.
Proof. reflexivity. Qed.
Example gate_shape3:YjPr=Dec(strlit "i")One(panLang.Const(n2w 0))YjPs.
Proof. reflexivity. Qed.
Example gate_shape4:YjPs=Seq YgP(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.
Example gate_plain:forallb(fun q=>negb(wide_body q))[Ykc;YjPq;YjPr;YjPs;panLang.Return(panLang.Const(n2w 0))]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjPt {F}(gate u:state 64 F)q:reached Ykc gate q u ->wide_body q=true ->exists head,lreach Ykc gate YgP head/\Yx head=Yx gate/\ (forall k0,k0=strlit "written" \/k0=strlit "set_for" ->FLOOKUP(locals head)k0=FLOOKUP(locals gate)k0) /\reached YgP head q u.
Proof.
intros At Wide;pose proof gate_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&_).
assert(No:forall p,negb(wide_body p)=true ->q<>p)by(intros p N ->;rewrite Wide in N;discriminate N).
rewrite gate_shape1 in At;destruct(YiOi _ _ _ _ _ _ _ At)as[Eq|(v1&E1&S1&A1)];[rewrite<-gate_shape1 in Eq;destruct(No _ P1 Eq)|].
rewrite gate_shape2 in A1;destruct(YiOi _ _ _ _ _ _ _ A1)as[Eq|(v2&E2&S2&A2)];[rewrite<-gate_shape2 in Eq;destruct(No _ P2 Eq)|].
rewrite gate_shape3 in A2;destruct(YiOi _ _ _ _ _ _ _ A2)as[Eq|(v3&E3&S3&A3)];[rewrite<-gate_shape3 in Eq;destruct(No _ P3 Eq)|].
rewrite gate_shape4 in A3;destruct(YiOg _ _ _ _ _ A3)as[Eq|[In1|(m&_&In2)]].
- rewrite<-gate_shape4 in Eq;destruct(No _ P4 Eq).
- exists(set_var(strlit "i")v3(set_var(strlit "n")v2(set_var(strlit "auths")v1 gate))).
split;[|split;[reflexivity|split;[|exact In1]]].
+rewrite gate_shape1;eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|]|]|]|].
*exact(l_dec _ _ _ _ _ _ E1 S1).
*rewrite gate_shape2;exact(l_dec _ _ _ _ _ _ E2 S2).
*rewrite gate_shape3;exact(l_dec _ _ _ _ _ _ E3 S3).
*rewrite gate_shape4;apply l_seql.
+intros k0[->| ->];cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
- destruct(No _ P5(YiOn _ _ _ _ In2)).
Qed.
Theorem YjPu input ctxt s0 k(prep depth entry gate:S0)lower q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->lreach YcA entry Ykc gate ->reached Ykc gate q u ->wide_body q=true ->lower<=clock u ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\lreach Ykc gate YgP head/\reached YgP head q u/\ delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Wide Time.
destruct(YjPt gate u q In Wide)as(head&Ghead&SameH&LocH&Inner).
assert(Two:lower+1+1<=clock prep).
{ pose proof(YjOd prep depth entry q u Step Visit(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)In)Wide);lia. }
destruct(YjO4 input ctxt s0 k prep depth entry gate head lower D U P Pk Env Opened At Two Step Same Visit Pre Ghead SameH LocH)as(st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&Ctx).
exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial.
split;[exact W|split;[exact Sf|split;[exact Ghead|split;[exact Inner|split;[exact Ctx|]]]]].
exact(YjJE input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial(lower+1)q u D U P Ctx Inner ltac:(lia)Wide).
Qed.
Example setters_are_not_sites:Yzn(Yh guestFn_set_code)=false/\Yzn(Yh guestFn_increment_nonce)=false.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YjPv(start depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)q u:mapped start ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->reached YgP head q u ->YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u ->Yzn q=true ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u/\exists K1,Y7 u bs tx msg fence first(fun b len=>owns b len \/K1 b len).
Proof.
intros M Ctx At Loc Sq;destruct Loc as[(mid&ls&rt&Rm&Enter&J&_&Eq)|[(_&Ext&K1&Sc)|(key&Which&_)]].
- destruct(YjOj _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)as(_&_&_&Pre0&_&_&Ord).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(dc_head _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)Rm))as Mm.
assert(Ju:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u).
{ rewrite Eq;exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns mid(set_locals ls(dec_clock mid))Mm Pre0 Ord eq_refl eq_refl eq_refl J). }
split;[exact Ju|exists(fun _ _=>False)].
refine(Yd3 u bs tx msg fence first owns _ _(proj1(proj1(proj1(proj2(proj1 Ju)))))).
intros b len[O|[]];exact O.
- split;[|exists K1;exact(proj2 Sc)].
destruct Sc as(((Lay&Rest) &More) &_).
exact(conj(conj(Yfos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u Ext Lay)Rest)More).
- exfalso;destruct setters_are_not_sites as(N1&N2);destruct Which as[Eq|Eq];rewrite Eq in Sq;[rewrite Sq in N1;discriminate N1|rewrite Sq in N2;discriminate N2].
Qed.
End Qcxt.
Module Qcxu.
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
Import QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP Qf2 QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QgV QmJ QbCU QbCY QbCX QbCh QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QqP Qb2s Qadp Qgb QvB QdL QfR Qqm QU2 QDC QRI Qwf QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT QbY Qfw Qa3 Qoa QLu QIL Q0h QaR Qa4 QLT QCI Qmk MessageFields QG5 QbZ QSV QbM Qbq QbA6 Qos Qg7 QSK QGD Qagi QbKM QfG QaCn Qhf QhS QaMl QWM Qaqw QbKO Q7L QsC QDU QbIU Qhx ProtectedGlobal Qgv QcB QHR QcDL QaX Qo3 Qrl Qit Qao Qex FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QwC QaP Qo7 Qbb QpC CoreSites3 Qko QbL QDL Q6N Qe7 QiP Qc7 Qbs Qdu QrD QeL QaM QpN QkC QxB SiteTracker QcF QlD Qas Qau Qa8 QaT QQ QG QJ Qab QT QN QdB QcSW Qcxf QV7 Qcxk Qcxs Qcxe Qcxt QbLM Qcf Q14 QTe Qr1 Qdg Qaj QaH Qai Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example readers_are_sites:forallb(fun g=>Yzn(Qcf.bodyof g) &&wide_body(Qcf.bodyof g))(strlit "get_code"::Yfps)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjPw input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->YiNw lower entry.
Proof.
intros D start U P Pk Env Opened At Step Same Visit gate g u Pre Ins Time Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Site:Yzn(Qcf.bodyof g)=true/\wide_body(Qcf.bodyof g)=true).
{ assert(I:In g(strlit "get_code"::Yfps))by(destruct Name as[N|N];[right;exact N|left;exact(eq_sym N)]).
pose proof(proj1(forallb_forall _ _)readers_are_sites g I)as X;cbv beta in X;exact(proj1(andb_true_iff _ _)X). }
destruct Site as(Sq&Wide).
destruct(YjPu input ctxt s0 k prep depth entry gate lower _ u D U P Pk Env Opened At Step Same Visit Pre Ins Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&_&Inner&Ctx&Loc).
destruct(YjPv start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial _ u M Ctx Inner Loc Sq)as(J&_).
exists written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns.
split;[exact W|split;[exact Sf|split;[exact(proj1(proj1 J))|]]].
intros _;exact(dc_regions _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx).
Qed.
End Qcxu.
Module Qcxv.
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
Import QyC QO1 QQA QbKQ QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QgV QmJ QbCU QbCY QbCX QbCh QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QqP Qb2s Qadp Qgb QvB QdL QfR Qqm QU2 QDC QRI Qwf QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT QbY Qfw Qa3 Qoa QLu QIL Q0h QaR Qa4 QLT QCI Qmk MessageFields QG5 QbZ QSV QbM Qbq Qg7 QSK QGD Qagi QbKM QfG QaCn Qhf QhS QaMl QWM Qaqw QbKO Q7L QsC QDU QbIU Qhx ProtectedGlobal Qgv QcB QHR QcDL QaX QaE Qo3 Qrl Qit Qao Qex FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QwC QaP Qo7 Qbb QpC CoreSites3 Qko QbL QDL Q6N Qe7 QiP Qc7 Qbs Qdu QrD QeL QaM QpN QkC QxB QbLM SiteTracker QcF QlD Qas Qau Qa8 QaT QG QJ QY Qab Qac QdB QQ QT QN Qcxf QV7 Qcxk Qcxs Qcxe Qcxt Qww Q1F Q14 QTe QUN Qr1 Qdg Qaj QaH QaQ Qai Qah QbIp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example journal_is_a_site:Yzn(YMJ false)=true/\wide_body(YMJ false)=true/\ Yzn(Yh guestFn_destroy_storage)=true/\wide_body(Yh guestFn_destroy_storage)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjPx input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->forall q u,reached YcA entry q u ->lower<=clock u ->Yzn q=true ->wide_body q=true ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\reached YgP head q u/\YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u.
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
Theorem YjPy input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->forall u,reached YcA entry(YMJ false)u ->lower<=clock u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Pk Env Opened At Step Same Visit u Ins Time;destruct journal_is_a_site as(Sq&Wide&_).
destruct(YjPx input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit _ u Ins Time Sq Wide)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&Ctx&Inner&J).
destruct(YjOj _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)as(_&_&_&_&_&OwnLog&_).
exists bs,tx,msg,fence,first,owns,log.
split;[exact(proj1(proj1(proj1(proj2(proj1 J)))))|split;[exact OwnLog|]].
exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ u Inner)).
Qed.
Theorem YjPz input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->forall u,reached YcA entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y3x u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit u Ins Time;destruct journal_is_a_site as(_&_&Sq&Wide).
destruct(YjPx input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit _ u Ins Time Sq Wide)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&Ctx&Inner&J).
exact(Yemk u tx fence(proj1(proj2(proj2 J)))).
Qed.
End Qcxv.
Module Qcxw.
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
Import QyC QO1 QQA QbKQ QbKa QSN QKY QIy QK9 QKL Qw5 QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ LinRel LinDom QAT QIB QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QCF QRz Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qln Qb3e Qarr QatS QBR QbJ9 QIJ Qb1c Qb1f Qb1Y QFg QEw Qkm QHP QbJn QbK5 QbJu QbJw QbEY QbEq Qqo Q0d Q8c Qzk QvO QF5 Qb0j QgV QmJ QbCU QbCY QbCX QbCh QbCk Qem QbCq Qj5 Qgn QXJ Qh5 Qeg QmM Qhl Qj7 Qh7 QqP Qb2s Qadp QaYE Qgb QvB QdL QfR Qqm QU2 QDC QRI Qwf QwY Q0J Qgk Ql8 Q2f QmG QQa QZO QbF2 QPa QPO Qoz Qtb QBG Qcu QU5 Qkt Qa9F QE6 Qa3D QPj Q9i Qard QbCP QbCe QbDO QbDS QV5 Q4M QPr QnJ QD7 QsL QadP Qwi Qub Qgz QbC8 QbD2 Q9c Qfs Qkj Qbz Qfv Qhz QiS Qjf Qaqq Qjz QAt QjT QbY Qfw Qa3 Qoa QLu QIL Q0h QaR Qa4 QLT QCI Qmk MessageFields QG5 QbZ QSV QbM Qbq QbA6 Qos Qg7 QSK QcDA QGD Qagi QbKM QfG QaCn Qhf QhS QaMl QWM Qaqw QbKO Q7L QsC QDU QbIU Qhx ProtectedGlobal Qgv QcB QHR QcDL QaX Qo3 Qrl Qit Qao Qex FrameIterationWork RunInvCont SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QwC QaP Qo7 Qbb QpC CoreSites3 Qko QbL QDL Q6N Qe7 QiP Qc7 Qbs Qdu QrD QeL QaM QpN QkC QbLL QbIl QxB QbLM SiteTracker Qcf QcF Qcy QlD QHr QOE QaG QdQ Qas Qau Qa8 QaT QQ QG QJ Qaf QY Qab Qac QU QT QN QdB QcSW Qcxf QV7 Qcxk Qcxs Qcxe Qcxt QbMt QbMs Q14 Qmm QTe Qb0 Qbu Qr1 Qdg Qaj QaH Qai Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition YjQ0 {F}(lower:N)(en:state 64 F):=forall gate e,lreach YcA en Ykc gate ->reached Ykc gate(Yh guestFn_warm_address)e ->lower<=clock e ->exists w d child bs pl rows n bo arr tx log buf ws dir floor(packet stop msg fence first:word 64)owns,Ya gate(strlit "written")w/\Ya gate(strlit "set_for")d/\Ydu e child msg/\ YlO w d bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns e(fun _ _=>False).
Theorem YjQ1 {F}(en:state 64 F)lower:panSem.code en=Yi ->YjQ0 lower en ->YiNx lower en.
Proof.
intros C Cats site u xs b ls rt V Here Enter e Time.
pose proof(entry_body _ _ _ _ _ _(YJ _ _ C _ _ V)Enter)as Id.
change(b=Yh guestFn_warm_address)in Id;subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ V Here Enter)as At;fold e in At.
destruct(YfuO en e C At)as(gate&Pre&Sub).
destruct(Cats gate e Pre Sub Time)as(w&d&child&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Handle&Layout).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
destruct(YfuP e bs tx msg fence first owns child(proj1 Scan)Handle)as(hp&row&H&Cap&Active&Slot&Ready&_).
exists hp,child,row;split;[exact H|split;[exact Cap|split;[exact Active|split;[exact Slot|split;[exact Ready|]]]]].
intros g written second aa dd Pg Path W S Group.
pose proof(YbD _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Enter)as Reach.
destruct(Cats g e Pg Reach Time)as(w' &d' &child' &bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &buf' &ws' &dir' &floor' &packet' &stop' &msg' &fence' &first' &owns' &W' &S' &Handle' &Layout').
unfold Ya in W,S,W',S';rewrite W in W';rewrite S in S';injection W' as<-;injection S' as<-.
assert(Pair:Yd6 e hp(YtM Ync written)[auth_row written aa;auth_row second dd]).
{ apply(Yyc u e hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
pose proof(Yfpp e written second bs' pl' rows' n' bo' arr' tx' log' buf' ws' dir' floor' packet' stop' msg' fence' first' owns' _ Layout' hp aa dd H Pair)as Runtime.
destruct(YfuP e _ _ _ _ _ _ child' Runtime Handle')as(h' &r&H' &_&Active' &Slot' &Ready' &Apart).
unfold YF in Active,Active';rewrite Active in Active';injection Active' as<-.
rewrite Slot in Slot';injection Slot' as Addr.
pose proof(Ya9 e hp h' row r Ready Ready' Addr)as<-.
intros peer I c len p k Seg Part;exact(Apart c len p k(or_intror(ex_intro _ peer(conj I Seg)))Part).
Qed.
Lemma YjQ2 {F}(s:state 64 F)child msg:YF s child ->Ybh s child msg ->Ydu s child msg.
Proof.
intros A(L&_);unfold Y8 in L.
destruct(memory s(child+n2w 168)%w)as[a]eqn:Ea;destruct(memory s(msg+n2w 152)%w)as[b]eqn:Eb;cbn[theWord]in L;subst b.
exists a;split;[exact A|split;[exact Ea|exact Eb]].
Qed.
Example warm_is_a_site:Yzn(Yh guestFn_warm_address)=true/\wide_body(Yh guestFn_warm_address)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjQ3 input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhk0 start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->YiNx lower entry.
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
End Qcxw.
Module Qcxx.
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
Import QbE5 QbB1 QbAy QbB0 Q9d QbQg QZj Q8p QbBU QbBV QbBX Q93 QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 QAU Q5O Q1K Q8V Qqo QP8 QPa QPO QU5 QuK Qi2 Qe4 QIS QJk Qwf BBJump BBSwap BBPc BBCopy Qzt Qb5d Q9P Q9F Qb5e Qb5f QjJ Q2I QQ2 RunInvCont QKY QK9 QKL QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QvB QBW Qtb QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ QAT QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QRz QRU QuX QIB LinDom LinRel QbQz QRo Q7S QbRZ QadW QaMd QCF QAx Qaqm Qw5 QPP Qh8 QTK QG5 Q4M QDC Q8v QdL Qqm QPr QZO QBG MessageFields QwY Q2f QRI QmG QQa Qkt Qa9F QE6 Qa3D QbF2 QSV Qadp QmM Qyo QU2 QPj QgV QmJ Q0J QbCU QbCY QbCX Qgk QbCP QbCe QbCh QbCk Qard Qem QbDO QbDS QV5 Qmk QD7 QsL Qh5 QXJ QadP Qwi Qgz QbC8 QbD2 Qfs Qkj Qbz QiS Qjf Qaqq Qjz QAt QjT Qoa QLu QbA6 Qos QSK Qub QzD QaCq Qhz QacV QIL ReachReturning Q0h QLT Qzk ReachKey QzF QbS5 QCI QbS6 Qbq QaR QbC5 QbC4 Qcu Q9c QbCH BBCall QbC7 QbY QbZ Qt8 Qh7 Qg7 Qoz QTO Qj7 FrameIterationWork QTP Qgb Qex QvO QLe QNp Qb0z QcCk QbQW Q6n Qacu QaMt QZT QyC QO1 QQA Qca QbKQ QSN QbM Qa3 QIy QaG Qnh QbLV Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qfw Qln QbOc Qb3e Qhl Qarr QatS Quz QBR QvW QnJ QbJ9 QF5 QIJ Qb1c Qb1f Qb1Y Qeg QFg QEw Qkm QHP Qf2 QbJn QbK5 QbJu QbJw QbEY QbEq QpN Q0d Qb0j Qck QbCq Qa4 Qgn QfR Ql8 QqP Qb2s QWO QGD Qagi Qks QbKM QkC QaCn QhS Qjb Qhf QaMl QWM QcY Qaqw QbKO Q7L QsC QDU QbIU Qhx Qr7 Qbj ProtectedGlobal QlD Qgv QHR QcDL QaX Qo3 Qrl Qit SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qbm Qow Qa6 QeL QrD QwC Qo7 QpC CoreSites3 Qdu Qko QDL Q6N Qe7 QiP Qc7 QaM Qj5 QBa Qfv QCQ QbL Qao QfG QlU Qbb QaZ QdV QcJ Qhi Q7r QaC Qaw Qah Qay Qa7 QaE QcB QbU QaP QBJ Qf7 Qez QbN4 Qbs Qww Q7O QcDb QcEf QcD1 QcCu QbQX QbQV QbKu Qlt QcSU QcCr QbIl QbLM QxB Q8c SiteTracker Qas Qau Qa8 Qae Qaa QcP QbG QaT QZ QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QdB Qcxf QV7 Qcxk Qcxi Qcxs Qcxe QUN Q14 QcF Q5B Qkf QTe Qr1 Qdg Qaj QaH Qai Qdv Qcxd Qcxj Qcxt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Theorem YjQ4 input ctxt s0 k prep depth entry gate head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->lower+1+1<=clock prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->lreach YcA entry Ykc gate ->lreach Ykc gate YgP head ->Yx head=Yx gate ->(forall k0,k0=strlit "written" \/k0=strlit "set_for" ->FLOOKUP(locals head)k0=FLOOKUP(locals gate)k0) ->exists st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ YbX bs tx log bo arr floor/\ delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial.
Proof.
intros D start U P OPk CreateEnv Opened At Time2 Step Same Visit Pre Ghead SameH LocH.
pose proof(YjNu _ _ OPk)as Pk.
assert(Time:lower+1<=clock prep)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yac _ _ _ D)as Base0.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(reached_trans _ _ _ _ _ _ At Step)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men Visit)as Mc.
pose proof(eq_trans(Yfze depth entry(proj1 Men)Visit)Same)as SameE.
assert(Warm:Yg3j start(lower+1)).
{ intros sc Rc Ts;destruct(Yhk1 _ _ Pk sc Rc Ts)as(a1&a2&a3&a4&a5&a6&a7&a8&X&_);exists a1,a2,a3,a4,a5,a6,a7,a8;exact X. }
destruct(Yg3b start prep(proj1 M)At)as(o&ls&rt&child&t&msg&Ro&Enter&Run&Eq&Name).
assert(T:lower<=clock t)by(rewrite Eq in Time;change(lower+1<=clock t)in Time;lia).
pose proof(YXd _ _ _ Run)as Tick;change(clock t<clock o-1)in Tick.
assert(To:lower+1<=clock o)by lia.
destruct(Y17 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Lay0).
assert(Lay:opened_child_layout prep child)by(rewrite Eq;exact Lay0).
assert(Cases:Yg3a start(lower+1)).
{ refine(Yg3m start(lower+1)M Base0 U P Warm _).
intros caller m0 Rc T0 N0;exact(CreateEnv caller m0 Rc T0 N0). }
assert(Nonempty:forall env,~Yhv o msg env).
{ intros env Empty.
destruct(Yd23 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg env Name Empty)as(Link&_&_&Env&Zero).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
pose proof Lay0 as(Fr0&Ev0&_).
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Men);apply(Ycn depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
assert(V0:Yl depth child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst SameT:memory depth=memory t);exact Link).
destruct(Yf9z depth entry child msg Men Active Cells V0 Visit)as(te&cnt&E&C&Pos).
unfold Yl in E,C,Env,Zero;rewrite(f_equal fst SameT:memory depth=memory t),Env in E;injection E as<-.
rewrite(f_equal fst SameT:memory depth=memory t),Zero in C;injection C as<-;contradiction. }
destruct(Yg3Z input ctxt s0 k o msg(lower+1)D U P Ro To Name)as[(env&Empty)|(en&w&Path&Data& [Creation|Call])].
{ exfalso;exact(Nonempty env Empty). }
{ destruct Creation as(Rw&Mw&Pw).
pose proof(proj1(path_mapped _ _ _ _ M Rw))as Cw.
destruct(YjO0 w en o msg Cw Pw Path Mw)as(lw&Ew&Mn&Eo).
assert(Rtc:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(Ep:reached Yco(set_locals lw(dec_clock w))YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _ Eo _).
exact(continuation_run(strlit "child")One _ _ YaA o YfN ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtc)). }
destruct(Opened w o t prep lw ls rt child msg Time2 Ro Enter Run Eq Name Mw Mn Data Ew Ep Rw)as(env& (_&_&Env&Zero) &Link).
pose proof Lay0 as(Fr0&Ev0&_).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Men);apply(Ycn depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
destruct(Yf9z depth entry child msg Men Active Cells ltac:(unfold Yl in*;rewrite(f_equal fst Same:memory depth=memory prep);exact Link)Visit)as(te&cnt&E&C&Pos).
exfalso;unfold Yl in E,C,Env,Zero;rewrite(f_equal fst Same:memory depth=memory prep)in E,C.
rewrite Env in E;injection E as<-;rewrite Zero in C;injection C as<-;contradiction. }
destruct Call as(sc&e&Rc&Mc0&CE&Me&G&Route&Pw).
assert(Rtw:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(WP:reached(YrQ(strlit "process_message"))w YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Pw Path)_).
exact(continuation_run(strlit "child")One _ _ YaA o YfN ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtw)). }
destruct(YhhW input ctxt s0 k o ls rt t child msg prep e sc w lower D U P(Yhk1 _ _ Pk)(Yhk2 _ _ Pk)Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as(_&Fr&_&Root&L152&L160&Act&K112).
pose proof(YjOi input ctxt s0 k o ls rt t child msg prep e sc w lower D U P OPk Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as ScanF.
destruct Root as(b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&a1&a2&_&_&Links).
destruct ScanF as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Sc&Ix&B88&Pk1&Cover&Opk&BsA&ArrF&Jp&StP&RdP&Jord).
assert(JbP:w2n log+YP<=w2n arr+128)by(unfold YjOe in Jord;lia).
assert(Plinks:Yvb prep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child).
{ split;[|split;[exact Links|exact(conj L152 L160)]].
exact(Yd3 prep bs tx msg fence first owns _ Cover(proj1 Sc)). }
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
pose proof(YiNs input ctxt s0 k prep depth entry lower D U P Cases At ltac:(lia)Step Same Visit)as Key0.
pose proof(reached_trans _ _ _ _ _ _ Ren Visit)as Rentry.
destruct(YhhE input ctxt s0 k entry gate D Rentry Pre Key0)as(written&second&Base&Order&Pair&W&Sf&H&Fg).
pose proof(path_mapped _ _ _ _ Mc(Yaa _ _ _ _ Pre))as Mg.
pose proof(path_mapped _ _ _ _ Mg(Yaa _ _ _ _ Ghead))as Mh.
assert(DomC:memaddrs entry=memaddrs prep)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be entry=be prep)by exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Step Visit)).
pose proof(Yzi prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst SameE)(f_equal snd SameE)DomC BeC Own(conj Sc Ix))as ScanC.
assert(Pentry:Yvb entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)by exact(Yfp1 prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal snd SameE)DomC BeC(fun a _ _=>f_equal(fun m=>m a)(f_equal fst SameE))Plinks).
pose proof Pair as(top&aa&bb&Ht&Alh&Limh&_).
pose proof(YhhL entry gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child written top Pentry Fg H Ht Alh Limh Fr)as Pgate.
destruct(Yfoo entry gate bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written top owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg Ht Alh Limh)as(Directory&Sep&Lookup&IndexCover).
pose proof(Yfot written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate top Base Pair Ht Directory Lookup IndexCover)as InitialLayout.
pose proof(Yed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Directory)as Sg.
assert(SiteE:reached YcA entry YgP head)by exact(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)(Yaa _ _ _ _ Ghead)).
assert(Rhead:reached QG.entry_call start YgP head)by exact(reached_trans _ _ _ _ _ _ Rentry SiteE).
assert(ActC:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Act).
assert(Outside:forall a,YjO1 child msg a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pentry)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by exact(YmJ _ _ _ HR H);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yo by(pose proof(w2n_lt written);lia);lia. }
destruct(Yfuj input ctxt s0 k entry D Rentry)as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre0:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(YkX bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
pose proof(YmJ _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(EbF:bsF=bs)by(pose proof(proj1(Keys _ _ FromSt))as K0;rewrite Gbs9 in K0;injection K0 as E0;exact(eq_sym E0)).
subst bsF.
destruct(YA3 input ctxt s0 k st YcA entry bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y7R key ->reached YeH st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yai _ _ All _ _ _ _(YJ _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
assert(Jcall:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Jp).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH:w2n bs<=w2n Yy)by lia.
pose proof(YlI bs BsH)as KLo.
destruct(YzB start st M Base0 Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(OwnKb:owns(YD bs)64).
{ apply Cover;unfold YS,Yaj,YdF,YbC,journal_output_regions,YL8,YcuI;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yaj,YdF,YbC,journal_output_regions,YL8,YcuI;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
destruct(YcvU input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bs)by(pose proof(proj1(Keys YeH st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0).
subst bs0.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached YeH st p0 u ->FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(Scall:storage_before entry tx fence).
{ apply(YEr prep entry tx fence StP DomC);[rewrite(f_equal snd SameE:globals entry=globals prep);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst SameE))]. }
assert(Sgate:storage_before gate tx fence).
{ apply(YEr entry gate tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1 Sg)as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rgate:Yc7 gate tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(YmJ _ hp0 written Hp0 H)as E0;subst hp0.
apply(YGx entry gate tx written top0(Yhjz prep entry tx RdP(f_equal fst SameE)(f_equal snd SameE)DomC BeC)H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jgate:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate).
{ split;[split;[exact InitialLayout|split;[exact(conj Sg Sep)|split;[exact Pair|]]]|exact(conj Pgate(conj Sgate Rgate))].
intros a _;exact(eq_sym(f_equal(fun m=>m a)(f_equal fst SameH))). }
assert(DomH:memaddrs head=memaddrs gate)by(rewrite(proj2 Mh),(proj2 Mg);reflexivity).
pose proof(reached_byte_order _ _ _ _(Yaa _ _ _ _ Ghead))as BeH.
assert(Bounds0:YbX bs tx log bo arr floor)by(unfold YjOe in Jord;unfold YbX;repeat split;lia).
exists st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,msg,fence,first,owns,wsF,nib,top.
split;[exact W|split;[exact Sf|split;[exact Bounds0|constructor]]].
all:try assumption.
- exact(reached_trans _ _ _ _ _ _ FromSt SiteE).
- exact(reached_trans _ _ _ _ _ _ Visit SiteE).
- exact(proj1 Mc).
- intros p0 u0 R0;exact(conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0))).
- intros q u Rq;pose proof(proj2(Yai _ _(proj1 active_writer_table)_ entry _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ SiteE Rq)))as G0.
unfold YF;rewrite G0;exact ActC.
- intros b0 len[A|(-> & ->)];[exact(Cover b0 len A)|exact Opk].
- lia.
- lia.
- lia.
- lia.
- intros q u R0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt SiteE)R0)as Full.
unfold YbF;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);split;auto.
- unfold Ya in*;rewrite(LocH _(or_introl eq_refl));exact W.
- unfold Ya in*;rewrite(LocH _(or_intror eq_refl));exact Sf.
- lia.
- unfold Yn in*;rewrite(f_equal snd SameH:globals head=globals gate);exact Ht.
- exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate head Mg Pre0 ltac:(lia)SameH DomH BeH Jgate).
Qed.
Theorem YjQ5 input ctxt s0 k(prep depth entry gate:S0)lower q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->lreach YcA entry Ykc gate ->reached Ykc gate q u ->wide_body q=true ->lower<=clock u ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\lreach Ykc gate YgP head/\reached YgP head q u/\ YbX bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\YjPo head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q u.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Wide Time.
destruct(YjPt gate u q In Wide)as(head&Ghead&SameH&LocH&Inner).
assert(Two:lower+1+1<=clock prep).
{ pose proof(YjOd prep depth entry q u Step Visit(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Pre)In)Wide);lia. }
destruct(YjQ4 input ctxt s0 k prep depth entry gate head lower D U P Pk Env Opened At Two Step Same Visit Pre Ghead SameH LocH)as(st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&Bounds&Ctx).
exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial.
split;[exact W|split;[exact Sf|split;[exact Ghead|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|]]]]]].
exact(YjJE input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial(lower+1)q u D U P Ctx Inner ltac:(lia)Wide).
Qed.
End Qcxx.
Module Qcxy.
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
Import QbE5 QbB1 QbAy QbB0 Q9d QbQg QZj Q8p QbBU QbBV QbBX Q93 QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 QAU Q5O Q1K Q8V Qqo QP8 QPa QPO QU5 QuK Qi2 Qe4 QIS QJk Qwf BBJump BBSwap BBPc BBCopy Qzt Qb5d Q9P Q9F Qb5e Qb5f QjJ Q2I QQ2 RunInvCont QKY QK9 QKL QDy QHa QCC LowCells QJK QKy QLG QKF QEU QDH QLw QLx QKW QLv QMe QMV QNw QNx QM6 QNK QNV QLU QvB QBW Qtb QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ QAT QEW QJy QKG RmdEffect ShaEffect QOL QOu QCJ Qj0 QDD QL7 QCO Qw6 Qmx FirstDirectRows QSM QjN QRz QRU QuX QIB LinDom LinRel QbQz QRo Q7S QbRZ QadW QaMd QCF QAx Qaqm Qw5 QPP Qh8 QTK QG5 Q4M QDC Q8v QdL Qqm QPr QZO QBG MessageFields QwY Q2f QRI QmG QQa Qkt Qa9F QE6 Qa3D QbF2 QSV Qadp QmM QaYE QU2 QPj QgV QmJ Qpg Q0J QbCU QbCY QbCX Qgk QbCP QbCe QbCh QbCk Q9i Qard Qem QbDO QbDS QV5 Qmk QD7 QsL Qh5 QXJ QadP Qwi Qgz QbC8 QbD2 Qfs Qkj Qbz QiS Qjf Qaqq Qjz QAt QjT Qoa QLu QbA6 Qos QSK Qub QzD QaCq Qhz QacV QIL ReachReturning Q0h QLT Qzk ReachKey QzF QbS5 QCI QbS6 Qbq QaR QbC5 QbC4 Qcu Q9c QbCH BBCall QbC7 QbY QbZ Qt8 Qh7 Qg7 Qoz QTO Qj7 FrameIterationWork QTP Qgb Qex QvO QLe QNp Qb0z QcCk Qacu QaMt QZT QyC QO1 QQA QbKQ QbKa QSN QbM Qa3 QIy QbLV Qv8 QBs Qb12 Qb15 Qb14 Qb1J Qiz Qfw Qln Qb3e Qhl Qarr QatS QBR QnJ QbJ9 QF5 QIJ Qb1c Qb1f Qb1Y Qeg QFg QEw Qkm QHP Qf2 QbJn QbK5 QbJu QbJw QbEY QbEq QpN Q0d Qb0j QbCq Qa4 Qgn QfR Ql8 QHr QqP Qb2s QcDA QGD Qagi QbKM QkC QaCn QhS Qhf QaMl QWM Qaqw QbKO Q7L QsC QDU QbIU Qhx ProtectedGlobal QlD Qgv QHR QcDL QaX Qo3 Qrl Qit SiteEm PlacedSites Qr0 HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 QpC CoreSites3 Qdu Qko QDL Q6N Qe7 QiP Qc7 Q3d QaM Qj5 QBa Qfv QbL Qao QfG Qbb QaYG QaC Qaw Qah QcB QbU QaP Qbs QbIl QbLM QxB Q8c Qcf SiteTracker Qas Qau Qa8 QaT QQ QG QJ QY Qab Qac QU Qad QT QN QdB Qcxf Qcxe QUN QcF QTe Qr1 Qdg Qaj QaH Qai Qdv Qcxd Qcxt QbM8 QbLb QbM7 QbLJ Qd6 QcD6 QbJ QCr QJi QV7 Qcxk Qcxp Qcxo Qcxq Qcxs QcSX QcSY Qcxu Qcxv Qcxw Qcxx Qb1I.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Theorem YjQ6 {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra dst key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA en ->lreach YcA en Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate(Yh guestFn_jset)u ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->YiNy u dst ->Yca 32 owns key -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbX bs tx log bo arr floor ->YiO1 u written second tx dst key.
Proof.
intros M Base Root Prefix W At Layout Target Owned Regions J Geometry hp a d Ptr Pair.
destruct(Yfrh start en gate u written _ log M Base Root Prefix W At J)as(Names&Old).
exists bs,pl,rows,n,bo,arr,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(YnU owns[auth_row written a;auth_row second d]).
split;[exact(Yfri u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Target|split;[apply Yfrj;exact Owned|]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
Lemma word_same(s:S0)i a b:Ya s i a ->Ya s i b ->a=b.
Proof. unfold Ya;intros A B;pose proof(eq_trans(eq_sym A)B)as Same;injection Same as Same;exact Same. Qed.
Lemma YjQ7(Ext Kx:word 64->N->Prop)(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(u:S0):YPF Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/Kx b len)u Ext.
Proof.
intros(((Lay&_) &_) &Run).
destruct Lay as(hp&a&d&X&H&Al&Lim&Gr&Bnd&Pre&Cov&Scan&Ix).
exists hp,a,d,X;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Gr|split;[exact Bnd|split;[exact Pre|split;[|split;[|exact Ix]]]]]]]].
- intros h old fresh warm Hh Bl Tr W Group;apply(Cov h old fresh warm Hh Bl Tr W).
split;[|exact(proj2 Group)].
intros q I;destruct(proj1 Group q I)as(R&Away);split;[exact R|].
intros b len c size O Seg;exact(Away b len c size(or_introl O)Seg).
- exact(Yhha u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ X Run Scan).
Qed.
Lemma YjQ8(owns Kx:word 64->N->Prop)key:key_words key ->(forall b len,YLQ key b len ->Kx b len) ->Yca 20(fun b len=>owns b len \/Kx b len)key.
Proof.
intros(Fit&Words)Sub;split;[exact Fit|intros a Qa;exists key,24;split;[right;apply Sub;split;reflexivity|exact(Words a Qa)]].
Qed.
Example mutation_marks:Yzn(Yh guestFn_warm_address)=true/\wide_body(Yh guestFn_set_code)=true/\wide_body(Yh guestFn_increment_nonce)=true/\ Yzn(Yh guestFn_modify_state_commit)=true/\code_mark(Yh guestFn_modify_state_commit)=true/\code_mark(Yh guestFn_jset)=true/\code_mark Yjj=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example ts_declared:declared_word(strlit "ts")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.
  Definition setter_site start depth prep entry lower(gate:S0)q(e:S0):=exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\reached YgP head q e/\ YbX bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\ key_words key/\YPF(YLQ key)(YLQ key)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns e/\Ya e(strlit "addr")key/\ (q=Yh guestFn_set_code ->exists ptr clen,Ya e(strlit "code")ptr/\Ya e(strlit "code_len")clen) /\lower<=clock e.
Lemma setter_sites input ctxt s0 k(prep depth entry gate:S0)lower q e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->lreach YcA entry Ykc gate ->reached Ykc gate q e -> (q=Yh guestFn_set_code \/q=Yh guestFn_increment_nonce) ->lower<=clock e ->setter_site start depth prep entry lower gate q e.
Proof.
intros D start U P Pk Env Opened At Step Same Visit Pre In Which Time.
destruct mutation_marks as(Mw&Wc&Wn&_);destruct setters_are_not_sites as(Nc&Nn).
assert(Wide:wide_body q=true)by(destruct Which as[Eq|Eq];rewrite Eq;assumption).
assert(Not:Yzn q=false)by(destruct Which as[Eq|Eq];rewrite Eq;assumption).
destruct(YjQ5 input ctxt s0 k prep depth entry gate lower q e D U P Pk Env Opened At Step Same Visit Pre In Wide Time)as(head&st&child&written&second&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&W&Sf&_&Inner&Bounds&Ctx&Loc).
destruct Loc as[(mid&ls&rt&_&_&_&Eq&_)|[(Sq&_)|(key&_&Kw&Sc&Ka&Args)]].
- rewrite Eq,Mw in Not;discriminate Not.
- rewrite Sq in Not;discriminate Not.
- exists head,st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial,key.
split;[exact W|split;[exact Sf|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|split;[exact Kw|split;[exact Sc|split;[exact Ka|split;[exact Args|exact Time]]]]]]]]].
Qed.
  Lemma YjQ9(Ext Kx:word 64->N->Prop)(start depth prep entry gate st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)wsF nib initial key(x:S0):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA entry ->lreach YcA entry Ykc gate ->Ya gate(strlit "written")written ->reached Ykc gate(Yh guestFn_modify_state_commit)x ->reached YgP head(Yh guestFn_modify_state_commit)x ->YbX bs tx log bo arr floor ->delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->key_words key ->(forall b len,YLQ key b len ->Kx b len) ->YPF Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->Ya x(strlit "addr")key ->Yfqf x written second.
Proof.
intros M Base Root Pre W Gx Hx Bounds Ctx Kw Sub Sc Ka.
refine(Yfrk start entry gate x written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/Kx b len)Ext key M Base Root Pre W Gx(YjQ7 Ext Kx head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x Sc)_ Ka(YjQ8 owns Kx key Kw Sub)_(dc_packet _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx)_ Bounds).
- destruct Sc as((_&_&Before&hp&Hp&Rows) &_);split;[exact Before|exists hp;split;[exact Hp|exact(Rows 16(or_introl eq_refl))]].
- intros b len R;left;exact(dc_sub _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx b len R).
- exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ x Hx)).
Qed.
Theorem YjQA input ctxt s0 k(prep depth entry:S0)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->reached preparation prep Ya1 depth ->Yx depth=Yx prep ->reached Ya1 depth YcA entry ->YiO8 lower entry.
Proof.
intros D start U P Pk Env Opened At Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yac _ _ _ D)as Base;change(base_addr start=n2w sourceBase)in Base.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At Step)Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct mutation_marks as(_&_&_&Mc&Cc&Cj&Cu).
assert(TsWord:Yiq start(strlit "ts")).
{ change(Yiq s0(strlit "ts"));refine(Y3O(strlit "ts")guestAst _ s0 false _ D ts_declared);discriminate. }
intros gate written second Pre Order W S site f xs Writer Fee Here Other.
assert(Cg:panSem.code gate=Yi)by exact(proj1(path_mapped _ _ _ _ Men(Yaa _ _ _ _ Pre))).
assert(Into:forall u b ls rt,lreach Ykc gate site u ->QJ.entry_call u f xs b ls rt ->b=Qcf.bodyof f/\reached Ykc gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;split;[exact(Qcf.entry_body _ _ _ _ _ _(Ydb _ _ _ _ Cg Path)Ent)|].
exact(YTT _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
destruct(bool_decide(f=strlit "get_code"))eqn:Code;[exact Logic.I|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account;[intros u b ls rt _ _;exact Logic.I|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
- apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent;destruct(Into u b ls rt Path Ent)as(Eq&Gb).
change(b=Yh guestFn_increment_nonce)in Eq;subst b.
set(e:=set_locals ls(dec_clock u))in*;split;[intros;exact Logic.I|].
intros x X Time _;pose proof(Yeez _ _ _ _ X)as Cl.
destruct(setter_sites input ctxt s0 k prep depth entry gate lower _ e D U P Pk Env Opened At Step Same Visit Pre Gb(or_intror eq_refl)ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&W1&S1&Inner&Bounds&Ctx&Kw&Sc&Ka&_&_).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(YjPV(YLQ key)(YLQ key)input ctxt s0 k depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key(lower+1)e _ x D U P Ctx Inner Ka(proj1 Kw) (fun a Qa=>ex_intro _ key(ex_intro _ 24(conj(conj eq_refl eq_refl)(proj2 Kw a Qa))))Sc X ltac:(lia)Mc)as(Sx&Kx1).
exact(YjQ9 _ _ start depth prep entry gate st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key x M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb X) (reached_trans _ _ _ _ _ _ Inner X)Bounds Ctx Kw(fun b len R=>R)Sx(Kx1 eq_refl)).
- pose proof(Yfrf f Writer Fee Account Other Code Setter Recover Nonce)as Name;subst f.
intros u b ls rt Path Ent;destruct(Into u b ls rt Path Ent)as(Eq&Gb).
change(b=Yh guestFn_set_code)in Eq;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct(YrS _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Pre))Gb)TsWord)as(ts&Ts).
exists ts;split;[exact Ts|].
assert(Sites:lower<=clock e ->exists head st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\reached YgP head(Yh guestFn_set_code)e/\ YbX bs tx log bo arr floor/\delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial/\key_words key/\tx=ts/\aligned 3 hp/\ forall q x,reached(Yh guestFn_set_code)e q x ->lower<=clock x ->code_mark q=true ->YPF(YLQ key)(hashed(YLQ key)hp)head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x/\(q=Yh guestFn_modify_state_commit ->Ya x(strlit "addr")key) /\(q=Yjj ->Ya x(strlit "h")hp)).
{ intros Time;destruct(setter_sites input ctxt s0 k prep depth entry gate lower _ e D U P Pk Env Opened At Step Same Visit Pre Gb(or_introl eq_refl)Time)as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&W1&S1&Inner&Bounds&Ctx&Kw&Sc&Ka&Args&_).
destruct(Args eq_refl)as(ptr&clen&Kp&Kl).
pose proof(proj2 Sc)as Run;destruct Run as(hp&old&fresh&warm&Hp&Al&_&_&_&_&_&_&_&T1&_).
exists head,st,child,w1,s1,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,endp,msg,fence,first,owns,wsF,nib,initial,key,hp.
split;[exact W1|split;[exact S1|split;[exact Inner|split;[exact Bounds|split;[exact Ctx|split;[exact Kw|split;[pose proof(eq_trans(eq_sym T1)Ts)as Sts;injection Sts as Sts;exact Sts|split;[exact Al|]]]]]]]].
intros q x X Tx Mark.
exact(YjPd(YLQ key)(YLQ key)input ctxt s0 k depth prep entry st head child w1 s1 bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key hp ptr clen(lower+1)e q x D U P Ctx Inner Ka(proj1 Kw) (fun a Qa=>ex_intro _ key(ex_intro _ 24(conj(conj eq_refl eq_refl)(proj2 Kw a Qa))))Kp Kl Hp Sc X ltac:(lia)Mark). }
split;[|split;[intros;exact Logic.I|]].
+intros v x tab hash V Hash X Kh Slot Time _.
pose proof(Yeez _ _ _ _ X)as C1;pose proof(Yeez _ _ _ _ V)as C2.
destruct(Sites ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&hp&W1&S1&Inner&Bounds&Ctx&Kw&Tx1&Al&Each).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(Each _ v V ltac:(lia)Cu)as(_&_&Hv);specialize(Hv eq_refl).
assert(hash=hp)by exact(word_same _ _ _ _ Hash Hv);subst hash.
pose proof(reached_trans _ _ _ _ _ _ V X)as Vx.
destruct(Each _ x Vx Time Cj)as(Sx&_).
subst ts;refine(YjQ6 start entry gate x written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(fun b len=>owns b len \/hashed(YLQ key)hp b len)(YLQ key)tab hp M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb Vx)(YjQ7 _ _ head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x Sx)_ _ _ _ Bounds).
*destruct Sx as((_&_&_&top&Top&Rows) &_);destruct(Rows 48(or_intror eq_refl))as(row&Cell&Ready).
exists top,row;split;[exact Top|split;[|exact Ready]].
pose proof(eq_trans(eq_sym Cell)Slot)as Same1;injection Same1 as Same1;exact Same1.
*destruct(proj2 Sx)as(top&old&fresh&warm&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
destruct(Fits hp 32(or_intror(or_intror(conj eq_refl eq_refl))))as(_&_&End).
split;[pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia|].
intros a Qa;exists hp,32;split;[right;right;split;reflexivity|exact(YjPb hp a Al ltac:(lia)Qa)].
*intros b len R;left;exact(dc_sub _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx b len R).
*exact(proj1(dc_journal _ _ _ _ _ _ child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ _ _ Ctx _ x(reached_trans _ _ _ _ _ _ Inner Vx))).
+intros x X Time _;pose proof(Yeez _ _ _ _ X)as Cl.
destruct(Sites ltac:(lia))as(head&st&child&w1&s1&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&endp&msg&fence&first&owns&wsF&nib&initial&key&hp&W1&S1&Inner&Bounds&Ctx&Kw&_&_&Each).
assert(w1=written)by exact(word_same _ _ _ _ W1 W);assert(s1=second)by exact(word_same _ _ _ _ S1 S);subst w1 s1.
destruct(Each _ x X Time Cc)as(Sx&Kx1&_).
exact(YjQ9 _ _ start depth prep entry gate st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial key x M Base Root Pre W(reached_trans _ _ _ _ _ _ Gb X) (reached_trans _ _ _ _ _ _ Inner X)Bounds Ctx Kw(fun b len R=>or_introl R)Sx(Kx1 eq_refl)).
Qed.
  Theorem YjQB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YjNt start(lower+1) ->Yg3k start(lower+1) ->YjNx start(lower+1) ->YiOA start lower.
Proof.
intros D start U P OPk Env Opened prep depth entry At Step Same Visit.
pose proof(YjNu _ _ OPk)as Pk.
split;[exact(YjPw input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
split;[exact(YjQA input ctxt s0 k prep depth entry lower D U P OPk Env Opened At Step Same Visit)|].
split;[exact(YjPy input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
split;[exact(YjPz input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit)|].
exact(YjQ3 input ctxt s0 k prep depth entry lower D U P Pk Env Opened At Step Same Visit).
Qed.
End Qcxy.
Module Qcxz.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaa QcF QVh QEP QJ QT6 QGy QwE QQR.
Import QcO QWq Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QaE QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QnO QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qel Qau QYg.
Import QcwY QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw QdV QaX Qa5 QY7 Qnq Qfh Qic QkT Qbx QaJ QRq.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcx9 QY7 QdV QcU QcD Qbu.
    Import QcxV Qcx4 QcwY Qcx8 Qfh QnI QnO Qel Qln Qau Qbj QcxW QaM Qnh QCQ Qqs Qf0 QcxS QcxU QSJ QcxZ.
Local Opaque evaluate Yi guestAst.
  Theorem created_message_opened input ctxt s0 k lower(w o t p:S)lw ls rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock p ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->Ya o(strlit "msg")msg ->Ya w(strlit "msg")msg ->Ya(set_locals lw(dec_clock w))(strlit "msg")msg ->Yx o=Yx(set_locals lw(dec_clock w)) ->reached Yfp w Yco(set_locals lw(dec_clock w)) ->reached Yco(set_locals lw(dec_clock w))YaA p ->reached QG.entry_call start Yfp w ->exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcQ sc/\lower+1+1<=clock p/\reached YcQ sc YaA p/\ reached QG.entry_call start QcU.creation_body c/\caller_path(YoX(strlit "process_message"))Yfp w QcU.creation_body c/\ YNx start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall b len,base b len ->wide b len) /\ YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yaz p v q ->Yaz c v q) /\ (forall a,YC msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YC b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\ YbG p msg/\YDm p dir arr tx wide.
Proof.
intros D start U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yay _ _ _ _ EP)as T1.
pose proof(Yay _ _ _ _ WP)as T2.
pose proof(Yay _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yay _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YLO input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YC0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNg input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YQR input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y3R input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
destruct(YjNd input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as(wide&Inc&OpenS&Back&Msgs&Keeps).
rewrite<-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
refine(conj Rsc(conj TimeP(conj ToP(conj Rc(conj Path(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj _ _)))))))))))).
{ assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold YbG,Y8 in*.
rewrite !Msgs by(unfold YC;rewrite Yo by lia;lia);exact WarmC. }
destruct ReadsC as(parts&records&zones&ix&Frozen&Pieces).
assert(CtoP:reached QcU.creation_body c YaA p)by exact(reached_trans _ _ _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)).
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 Reg)as(hc&_&_&_&Phc&_&HcHi&_&_&FenceMsg&MsgFirst&_).
pose proof(proj1 DirF)as Pf.
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
destruct(YjNj(w2n hf)c p(proj1 Mpc)ltac:(exists hf;exact(conj Pf(conj(N.le_refl _)HfHi)))CtoP)as(top&Ptop&Grow&_).
pose proof(proj1 Reg)as(_&_&_&_&_&_&_&_&TxFence&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(Keep0:forall b len,YeK c hf dir parts records zones b len \/YV ix b len ->forall a,YC b len a ->memory p a=memory c a).
{ intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
apply(Keeps b len a Ow C);destruct C as(C1&C2);lia. }
exists parts,records,zones,ix;split.
- exact(YOy c p dir _ _ _ _ _ hf top Frozen Mpc Pf Ptop Grow(YbJ _ _ _ _ CtoP) (reached_byte_order _ _ _ _ CtoP) (YjNk c p(strlit "bal_accounts")ltac:(left;reflexivity) (proj1 Mpc)CtoP) (YjNk c p(Yag false)ltac:(right;left;reflexivity) (proj1 Mpc)CtoP)Keep0).
- intros b len(h0&Ph0&Pc).
assert(Pe:frozen_piece c dir parts records zones ix b len).
{ exists hf;split;[exact Pf|destruct Pc as[J1|I];[left|now right]].
exact(YwP c p hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b len J1). }
destruct(Pieces b len Pe)as(Ow&Lo&Hi&Out).
split;[exact(Inc b len Ow)|split;[exact Lo|split;[exact Hi|]]].
intros w0 q0 Lv;exact(Out w0 q0(Back w0 q0 Lv)).
Qed.
  Theorem opened_creation_empty input ctxt s0 k lower(w o t p:S)lw ls rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock p ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->Ya o(strlit "msg")msg ->Ya w(strlit "msg")msg ->Ya(set_locals lw(dec_clock w))(strlit "msg")msg ->Yx o=Yx(set_locals lw(dec_clock w)) ->reached Yfp w Yco(set_locals lw(dec_clock w)) ->reached Yco(set_locals lw(dec_clock w))YaA p ->reached QG.entry_call start Yfp w ->exists env,Yhv p msg env/\Yl p child 112=Word msg.
Proof.
intros D start U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt child msg D U P Systems Txs Rest TimeP Ro Ent Open Ep Mo Mw Men Gen WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&_&_&Entry&_&OpenS&_).
destruct Entry as(_&_&_&_&_&_&_&_&_&_&_& (_&_&Env1&_) &_).
destruct OpenS as(_&_& (_&Link&_) &_&_& (Env0&Empty&_) &_).
destruct Env1 as((Bound&Gap&_) &_).
exists fence;exact(conj(conj Bound(conj Gap(conj Env0 Empty)))Link).
Qed.
End Qcxz.
Module Qcy0.
Import QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcpS QcO.
  End Qcy0.
Module Qcy1.
Import QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcpS QHC QcO Qcxd Qcxy Qcxz.
Theorem YjQC input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YjAY(set_clock k s0).
Proof.
intros D cut U P Create Prior Systems Txs Limit.
refine(YjQB input ctxt s0 k(cut+1)D U P(YjNw input ctxt s0 k(cut+1)D U P Prior)Create _).
intros w o t p lw ls rt child msg.
exact(opened_creation_empty input ctxt s0 k(cut+1)w o t p lw ls rt child msg D U P Systems Txs Prior).
Qed.
End Qcy1.
Module Qcy2.
Import QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcpS QcO.
End Qcy2.
Module Qcy3.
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
Import QG Qai Qcd QJ Qaf QT QN Qah Qao QaH QaG Qab Qa4 FrameIterationWork.
Import QaR Qbq QjT Qx1 QhN QhS Qaa Qam QQ QaI QaN.
Import Q2o Qfa QdS QbM ProtectedGlobal QaX Qap Qaz Qdg.
Import lemmas.
Import Qzk QN QT Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ Qaa Qab Qao QaI.
Import ProtectedGlobal Qam QQ.
Import Parameters.
Import Qa5B Qdg Qap Qaz QbM Qdu Q2o Qfa QazD Qem QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QrR QcT9.
Theorem YjQD input ctxt s0 k lower x ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQ9 start lower ->reached QG.entry_call start Yce x ->YF x ev ->lower<=clock x ->YiPM x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybe5 start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybe6 start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeYW input ctxt s0 k lower s D U P Site ltac:(lia))as(child&rec&Fr&Lo&Gap& ((Ev&R&Empty&Stack) &_) &Buf0).
assert(Buf:YiPM s child)by exact Buf0.
pose proof(YMO s post(YJ _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybm _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YF in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbQ _ _ _ _ _ _(YdJ z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:YiPM post child).
{ destruct(YaB YE preparation s)as(j&W).
destruct(YCC s post j(YJ _ _(proj1 M)_ _ Site)Run W)as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(YiPN s post child Same Buf).
- apply(YiPN last post child End).
apply(YiPO en last child).
+intros i I;apply(YiQA input ctxt s0 k lower Yf9p(fun ev a H=>or_intror H)D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya8 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(YiPN s en child Same Buf). }
apply(YiPO z x child);[ |exact(YiPN post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold YnG in I;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qcy3.
Module Qcy4.
Import QcSm QcT7 QcT8.
Import Qag Qcf QjT Qaa Qn3 Qol QaU QbM QaH QfZ Qm3 QY Qnw QZ QT Qao Ql2 Qai Qnr Qaf QJ Qab QN QG Qis Qi0 QiS Qjf Qfa QjX Qjr QmG Qjz QcQ.
Import Base.
Import QT QbM Qai Qaf QJ QY QN QG QZ Qao Qjz QcF QcQ.
Import extra.
Import Qab Qfa Qi0 Q1K Qaa QZT QcF QY QxB QF5 Qag Qa6 QcQ.
Import ffi.
Import lemmas.
Import Qzk QvO Qa6 Qa4.
Import ProtectedGlobal.
Import Qaf Qag QbL QG Qfv.
Import QhS Qdu QaU QfZ QY QzD QcT0 Qi0 Qa3 Qf3 Qai.
Import QT QN QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qag ProtectedGlobal QY.
Import QZ Qaa QaU Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qai Qbq QG Qaf QaR Qa4.
Import SourceSemantics.
Import QbM.
Import SiteTracker.
Import Qjf Qjz QbWa QZ QT Qag QiS Qao QbBq QaU QfZ QbBj Q9d Qjr Qaf QJ Qab Qdu QY QN QG QbtX QbtR Qaa Qf3 Qa3 Ql2 QQa.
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
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qag Qao QG QY Qko QU1 QbBj QbBk QbBl QbBm QbBn QbBo QbtR QbtS QbtT QbtU QbtV QbtW.
Import QfZ QaP QpC SiteEm QaU QJ Qaf QN QT Qcf.
Import Qbtd Qco5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcoB QuW.
Local Opaque evaluate Yi guestAst.
Theorem YjQE input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y1v start cut ->Yii start cut ->Yj1F start cut.
Proof.
intros D start U P Setters Auth Sites x en fin r ev rec gas At Time Site Frame Geo Credit _ _ End Run TimeFin _.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQ4 input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Record&Floor).
pose proof Credit as((Evx&Curx&_) &Bound).
pose proof(proj1 Root)as E1;pose proof(proj1(proj2 Root))as E2.
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
pose proof Record as(FLo&Room&_);change scratchEnd with 2965299200 in Room;change(scratchStart<=w2n ev)in FLo.
assert(Re:YqB en ev rec)by(change(YqB(Yj en)ev rec);rewrite Frame;exact Root).
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Me:memory en=memory x)by exact(f_equal(@memory _ _)Frame).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yo;lia).
assert(Slots:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i[->| ->];apply Yo;lia).
assert(Flow:Yah r)by exact End.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
assert(Both:YqB fin ev rec/\spendable fin ev<=spendable en ev).
{ destruct(classic(YiQ en msg))as[Quiet|Busy].
- split;[|exact(Yh9k input ctxt s0 k en ev msg r fin D Site(proj1 Re)Record Ptr Quiet Run Flow)].
destruct(Ycz8 en fin r Ce Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yl;rewrite(YfXA input ctxt s0 k en ev msg(rec+n2w 16)%w r fin D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
- destruct(YiQ6 input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(FreshEn:Yhw en ev(rec+n2w 16)%w).
{ apply(Yuy x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yeq(w2n w)(globals en) ->YxF en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Record Floor Gap Run End TimeFin Ptr Busy). }
split.
+exact(YfRW input ctxt s0 k cut x en r fin ev rec D U P FreshEn Time At Site Frame Root Record Floor Gap Run End TimeFin Scopes(Y37(rec+n2w 16)%w ltac:(lia))).
+destruct(YdyH start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(B:forall i,i=64 \/i=192 ->Ybn fin ev i<=Ybn en ev i).
{ intros i Which;pose proof(Slots i Which)as Si.
refine(Yj1R input ctxt s0 k en fin r ev(rec+n2w 16)%w(ev+n2w i)%w cut D Site(proj1 Re)Record FreshEn ltac:(lia)ltac:(lia)ltac:(lia)Run Flow TimeFin _ _).
- intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yeq(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
- intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact(proj1 Re). }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhR)by(rewrite(Qcf.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yh9Y input ctxt s0 k site y args ls rt ev(ev+n2w i)%w o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Record ltac:(lia) (ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))). }
destruct Both as(Single&Pay);split.
- exact(proj1(proj1(Qi0.YbNJ fin ev rec)Single)).
- refine(N.le_trans _ _ _ Pay _);unfold spendable,Ybn,Yl in*;rewrite Me;exact Bound.
Qed.
End Qcy4.
Module Qcy5.
Import QcT5.
Import Base.
Import extra.
Import QZ QT Qca QjT QiS Qjf Qah Qn3 QmG Qol QaU QQ QbM QaH Qdg Qac Qai Qbm Qm3 Qjz Qnr Qaf Qfa QJ Qab QY QN QG Qnw Qak.
Import HostMemory.
Import BBCopy Qaw Qah QQ Qai QN QG.
Import Parameters SourceSemantics.
Import Qas.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
Import Qu2 Qaj Qao QbJ0 QY QJ Qaq Qaf QG QbEp QQ QN QT QbEq Qac Qaw Qah Qak Qdg QZ QOq QFg Qar Q5O Q1K Qca QaH Qai QcF QZT QF5 QxB.
Import panSem.
Import Qbm QJ Qab QY Qaf QN QT QbD QQ Qaq Qak QxB QuL QhS Qac Qdu Qao Qdg Qca.
Import asm.
Import QhA QY Qah Qaw.
Import SourceSemantics Parameters.
Import QOq Qu2 QxB QZT QF5.
Import ffi.
Import lemmas.
Import Qzk QZ QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qbm QQ Qaj Qab QuL QaH Qaf QG Qah Qak QbD Qaq QaU QbL.
Import list.
Import Qar QG Qfv Qao QaH.
Import QhS Qdu QbD QaU Qaq QY QzD Qdg QcT0 Qac QuL Qa3 QSw QacT QcE Qai QcT2 Qaw Qgv.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbm QuL QbD Qaj QQ QT Qdu Qdg QN QJ Qab Qac Qaf Qak QZ.
Import SourceSemantics.
Import QcSq QcSu QcSv QcSt QcSw Qu2 QOq QhA QQ QG Qab Qac QY Qah Qaw Qca Qaq QcE QcT3 QcSr Qfa QxQ Qai Qar QcT4 QcSm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjQF(start:state 64 HostMemory.HostMemory)lower cap:=forall prep en fin ev rec msg gas rv,gas<=cap ->reached QG.entry_call start preparation prep ->lower<=clock prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->reached preparation prep Ya1 en ->Yx en=Yx prep ->reached QG.entry_call start Ya1 en ->lower<=clock en ->YjY ev rec[] ->scratchStart<=w2n rec ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->QuL.root_credit en ev rec gas ->evaluate(Ya1,en)=(Some(panSem.Return rv),fin) ->QuL.root_credit fin ev rec gas.
  Theorem YjQG input ctxt s0 k en ev rec msg cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ en ->reached QG.entry_call start Ya1 en ->YjY ev rec[] ->scratchStart<=w2n rec ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec cap ->YiPr en ev rec cap -> (forall st r z,reached Ya1 en YaM st ->evaluate(YaM,st)=(r,z) ->Yah r ->YiPf st ev rec) ->Yej Ya1 en(fun s=>root_credit s ev rec cap)Ya1.
Proof.
intros D start Arena Root Geo Low Link Ext Credit(Delegate&Keep)Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
assert(Cells:Yd9 ev).
{ apply Ylw;rewrite<-(proj2 Me);apply(Ycn en ev _ Me(proj1 Geo));[lia|reflexivity|lia|reflexivity]. }
pose proof(Ybp9 en ev msg Me(proj1(proj1 Credit))Cells Link Ext(proj1(proj1 Geo))Keep)as Protected.
apply(YiPg en ev rec msg cap Me Geo Low(proj1(proj1 Credit))Link Ext).
intros site f args Help Here;apply orb_true_iff in Help as[Help|Help];apply bool_decide_spec in Help;subst f.
- exact(Delegate site args Here).
- intros s b ls rt r z At Live Enter Run Flow.
pose proof(YJ _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaM,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
set(st:=set_locals ls(dec_clock s))in*.
assert(Inside:reached Ya1 en YaM st).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Ybp7 en s ev msg site args C Link Protected At Here)as L.
refine(YiPc start st ev rec msg cap M(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Root Inside)Geo Low(proj1(proj1 Live))L Ext(YiPe input ctxt s0 k en st ev rec cap D Arena Root Inside(proj1(proj2(proj1 Credit)))Geo Low(Tables st r z Inside Run Flow))_ st r z(reached_root _ _) (Yz3 s st ev rec cap eq_refl Live)Run _).
+intros q xs I Call;exact(YiPV start en st ev rec cap M Root Inside Geo q xs Call).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YjQH input ctxt s0 k lower cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y1v start lower ->YjQF start lower cap.
Proof.
intros D start U P Setters Au prep en fin ev rec msg gas rv Limit SiteP CutP Exit Sub SameP Root Cut Geo Low Link Ext Credit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YiPX start en lower M(Qaw.Yac _ _ _ D)U P Root Cut)as Arena.
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Tables:forall st r z,reached Ya1 en YaM st ->evaluate(YaM,st)=(r,z) ->Yah r ->YiPf st ev rec).
{ intros st r z At Body Good a I.
pose proof(YiP8 _ _ _ _ _ _ _ _ Run At Body)as T.
pose proof(YiP9 _ _ _ _ _ _ Sub Run)as T1.
exact(timed_setter_frames start st z r(lower+1)a Setters(reached_trans _ _ _ _ _ _ Root At)Body Good ltac:(lia)). }
destruct(Yl en msg 8)as[te]eqn:Named.
destruct(decide(Yl en te 152=panSem.Word(n2w 0)))as[Empty|Present].
2:{ pose proof(YiQ1 input ctxt s0 k lower en ev rec msg gas D U P(Au prep en SiteP CutP Sub SameP Exit)Root Cut Geo Low Link Ext Credit)as Action.
exact(YjQG input ctxt s0 k en ev rec msg gas D Arena Root Geo Low Link Ext Credit Action Tables en _ fin(reached_root _ _)Credit Run Logic.I). }
destruct(YRE false en fin ev msg te rv(proj1 Me) (proj1(proj1 Credit)) (Ycn en ev 112 Me(proj1 Geo)ltac:(lia)eq_refl)Link Named Empty Run)as(st&z&v&At&Same&Dispatch&End).
apply(Yz3 z fin ev rec _(f_equal(@Yx _)End)).
pose proof(Yz3 en st ev rec _(f_equal(@Yx _)Same)Credit)as Live.
assert(L:Yl st ev 112=panSem.Word msg)by(change(Yl(Yj st)ev 112=panSem.Word msg);now rewrite Same).
refine(YiPc start st ev rec msg gas M(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Geo Low(proj1(proj1 Live))L Ext(YiPe input ctxt s0 k en st ev rec gas D Arena Root At(proj1(proj2(proj1 Credit)))Geo Low(Tables st _ z At Dispatch Logic.I))_ st _ z(reached_root _ _)Live Dispatch Logic.I).
intros site xs I Here;exact(YiPV start en st ev rec gas M Root At Geo site xs Here).
Qed.
Theorem YjQI input ctxt s0 k lower post cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower+1<=clock post ->cap<=200000000 ->YjQF start lower cap ->YiPq cap start post ->exists child rec gas,YjY child rec[] /\gas<=cap/\QuL.root_credit post child rec gas.
Proof.
intros D start U P Cut Cap Cases(u&child&rec&gas&work&Ready&Prep&Work&Geo&Gas&Meter&_).
exists child,rec,gas;split;[exact Geo|split;[exact Gas|]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(At:reached QG.entry_call start preparation u)by(exact(reached_child _ _ _ _ _ _ Ready(seq_left_run _ _ _))).
destruct Meter as((Ev&Cur&Tag) &Value&_).
assert(Fund:QuL.root_credit u child rec gas)by(split;[exact(conj Ev(conj Cur(spill_root u child rec Tag)))|lia]).
destruct(YCC u post work(YJ _ _(proj1 M)_ _ At)Prep Work)as[(Same&_)|(en&fin&ret&j&_&Same&Done&Grade&End&Price&Dom&Visit)].
- exact(Yz3 u post _ _ _ Same Fund).
- assert(Time:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
destruct(YcDK QG.entry_call start lower(lower+1)ltac:(lia)U P)as[U1 P1].
destruct(Yd7p input ctxt s0 k lower u D U1 P1 At Time)as(actual&R&Low).
rewrite Cur in R;injection R as<-.
destruct(Yd7n input ctxt s0 k u child lower D U1 P1 At Time Ev)as(msg&Link&Ext).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst Same:memory en=memory u);exact Link).
pose proof(Yxf _ _ _ _ Visit)as ToDepth;rewrite Prep in ToDepth;cbn in ToDepth.
exact(Yz3 fin post _ _ _ End(Cases u en fin child rec msg gas ret ltac:(lia)At Time ltac:(rewrite Prep;exact Cut)Visit Same(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Geo Low L Ext(Yz3 u en _ _ _ Same Fund)Done)).
Qed.
End Qcy5.
Module Qcy6.
Import QcT6 QcSm Qcy5.
Import Qhz QtJ Qoa QY.
Import Qac.
Import finite_map alist.
Import QN QT QJ Qcd QaH QG Qak Qaj.
Import asm.
Import QU QhS QaM QaX Qa3 Qa6 Qaj Qbb QQ QbL Qai.
Import Qa5 QHz.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Import QaMt QT QN QQ Qah Qaw Qa4.
Import Qai QY QJ QaH QbJ Qew Qex Qa3.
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
Import Qzk QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab QbJ QuL QaH Qcd QaA QG.
Import SourceSemantics.
Import Qah Qak QbL.
Import list.
Import Parameters.
Import QG QbJ Qfv Qao QaH.
Import QhS Qdu QY QMy QzD QcT0 Qac QuL Qa3 Qyf Qd7 QfN Qai QcT2 Qaw Qa5 QU Qco1 Qew QHz Qco2 QkV Qj2 Qco4 Qfa QcoA QAA QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QA1 QuW Qcy4.
Local Opaque evaluate Yi guestAst.
Theorem YjQJ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->Y1v start lower ->Yii start lower ->Yj1S start lower YEc.
Proof.
intros D start U P Pack Setters Auth Sites h Time Site First.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YLY start lower M(Yac _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcQ u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YPf start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjQH input ctxt s0 k lower 30000000 D U P Setters Auth)as Depth.
pose proof(YjQE input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(YcMe start h(proj1 M)Site)as(x&y&Earlier&Later&At&Call&End).
destruct(YiQ3 start x(proj1 M)At)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:forall prepared_state,lower<=clock prepared_state ->reached QG.entry_call start prepared prepared_state ->YiPq 30000000 start prepared_state).
{ intros prepared_state Cut prepared_site.
destruct(Yj1b input ctxt s0 k prepared_state lower D U P Warm Deploy Child Cut prepared_site)as(u&ev&rec&gas&work&Re&Prep&Grade&Geo&Cap&Rest).
exists u,ev,rec,gas,work;refine(conj Re(conj Prep(conj Grade(conj Geo(conj _ Rest)))));lia. }
destruct(YjQI input ctxt s0 k lower post 30000000 D U P ltac:(lia)ltac:(lia)Depth(Meter post ltac:(lia)Rp))as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOm z x ev rec w gas(Yz3 post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcd.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:QuL.root_credit last ev rec gas).
{ apply(Yj1A entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(Ykt x ev))as[Quiet|Busy].
- apply(Yz3 x t _ _ _);[|exact Launch].
exact(Yd8k x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj1C e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yj e));rewrite Frame;exact Mx).
assert(Ce:QuL.root_credit e ev rec gas)by(exact(Yz3 x e _ _ _(f_equal(@Yx _)Frame)Launch)).
exact(Yz3 e t _ _ _(Yj1D e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YCv _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (reached_trans _ _ _ _ _ _ Act Inside)Frame Geo Launch Cap Busy Exit Run ltac:(lia)Other). }
destruct(Yj19 h ev rec gas(Yz3 last h _ _ _ End Final))as(n&Pot&Max).
exists n;split;[exact Pot|change(n<=30000002);lia].
Qed.
End Qcy6.
Module QMH.
Import Qiu QcSm Qtf QcT9 Qcy3.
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
Import QT Qag QdZ QjT Qck QiS Qaa Qjf QaG QbE Qah Qn3 Qg1 QmG Qol QbJ QaU QQ QbM QaH Qac Qai Qaz Qm3 Qjz QdC Qnr Qd7 Qfa QkV QJ Qab QgH Qcd QY QN QG Qap QdS Qnw Qk2 Qak QaA.
Import HostMemory.
Import BBCopy Qah QQ Qai QN QG QgA.
Import Parameters SourceSemantics.
Import QaJ QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QbE Qcm QY Qjl QaG Qkj QdZ Qaa Qab Qac Qgk Qfs Ql8 Qgx Qa3 Qbq Qb6 Qap Qaz QaR QgI QjW Qah QQ Qai Qhn Qep QeQ QgA.
Import Qew QmD BBPc BBJump BBSwap BBCopy Qem QbS QfF QjT QhH QrQ QrR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA1 QuW Qcy4.
Local Opaque evaluate Yi guestAst.
Theorem YjQK input ctxt s0 k lower head ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQ9 start lower ->Y1v start(lower+1) ->Yii start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YF head ev ->YiPM head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcMe _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YF x ev).
{ unfold YF in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yap _ _(proj1 active_writer_table)(Qcd.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YjQD input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YYr input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(YeV input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(YiPN y head ev End).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(YerG _ _ _ _ _ Call)).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(YiPM last ev).
destruct(classic(Ykt x ev))as[Q|B].
- exact(YiPP en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Yce x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(YiPO en last ev);[|exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Ye9 ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold YnG in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya8 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold YnG in I;rewrite Yo by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiQP input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiC _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur(QY.reached_trans _ _ _ _ _ _ Xt(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y2U en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YjQL input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->Yj1S start(lower+1)YEc ->YiPH start(lower+1) ->YfzQ start(lower+1+1) ->YiBz start(lower+1).
Proof.
intros D start U P Setters Au Sites Heads Debits Steps head x y j At Past On Run Next Cut.
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(proj1(Ym2 start lower(lower+1)ltac:(lia)Au))as Au1.
pose proof(YiQE input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(YiQD input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields)as OpAuth.
pose proof(YiQD input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Yay _ _ _ _(Ycl head x Past))as Tx.
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Fund:exists n,YAo 1 head=Some n/\n<=30000002).
{ exact(Yj1c input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:Yln(Qb6.Yc9 head)).
{ apply(YgBJ head Fund);intros ev Ev;apply YdGp.
exact(YjQK input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev). }
assert(Blocks:YiPI start(lower+1)).
{ intros h z Ah Pz _ _.
exact(YiPL input ctxt s0 k z D(reached_trans _ _ _ _ _ _ Ah(Ycl h z Pz))). }
assert(Meter:Yrc head(lower+1)).
{ refine(YiPK input ctxt s0 k(lower+1)(lower+1)D U P(N.le_refl _)Debits Blocks head At Root _).
intros z Pz Oz Tz.
refine(proj1(YfzL start head(lower+1+1)_ _ z Pz Oz ltac:(lia))).
- destruct Fund as(n&Pot&_);pose proof(YdYB head n Pot)as Rs.
apply YfzO,(YfzP start(Qb6.Yc9 head)Rs(YdzI input ctxt s0 k lower head D U P At ltac:(lia)Rs(YiQQ input ctxt s0 k lower D U P(YiQB input ctxt s0 k lower D U P Setters OpAuth) (YiC _ _ Setters)Au1 Sites head At ltac:(lia)))).
intros ev Ev;exact(YiQR input ctxt s0 k lower head ev D U P Setters BufAuth Au1 Sites At ltac:(lia)Ev:Yae head ev).
- intros a b Pa Oa Ra Ob Cb(Ba&_).
destruct(YaB YE YR(dec_clock a))as(i&W).
exact(YfzO start b(Steps head a b i At Pa Oa Ra Ob Cb Ba W)). }
pose proof(proj1(YrF x(dec_clock x)(Meter x Past On ltac:(lia))eq_refl))as Ready.
intros;contradiction.
Qed.
End QMH.
Module Qcy7.
Import QuW Qiu Qtf QcT9.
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
Import QT QjT QiS Qjf Qn3 QmG Qol QbM QaH Qai Qm3 Qjz Qnr Qfa QJ Qab QG Qnw.
Import HostMemory.
Import BBCopy Qai QG.
Import Parameters SourceSemantics.
Import QT.
Import Qas QG QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qbq Qb6 QaR QjW Qai Qhn.
Import BBPc BBJump BBSwap BBCopy QjT.
Import QMH Qep Qem QA1 Qew QgI.
Open Scope N_scope.
Lemma YjQM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->Yj1S start(lower+1)YEc ->forall head,reached QG.entry_call start driver head ->lower+1<clock head ->Yln(Qb6.Yc9 head).
Proof.
intros D start U P Setters Au Sites Heads head At Cut.
pose proof(Ym2 start lower(lower+1)ltac:(lia)Au)as Au1.
pose proof(YiQE input ctxt s0 k lower D U P(proj2 Au))as Fields.
pose proof(YiQD input ctxt s0 k lower _(fun ev a H=>or_intror H)D Fields)as BufAuth.
assert(Fund:exists n,YAo 1 head=Some n/\n<=30000002).
{ exact(Yj1c input ctxt s0 k(lower+1)D Heads U P head ltac:(lia)At). }
assert(Root:Yln(Qb6.Yc9 head)).
{ apply(YgBJ head Fund);intros ev Ev;apply YdGp.
exact(YjQK input ctxt s0 k lower head ev D U P Setters BufAuth(proj1 Au1)Sites At ltac:(lia)Ev). }
exact Root.
Qed.
End Qcy7.
Module Qcy8.
Import Qiu Qtf QcT9 QcTF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QmD QcI QjT FrameIterationWork Qa4 QbE Qbq QaR QaH Qb6 Qai Qaz Qfa QJ Qjw QbS QN QG Qap.
Import Qha.
Import QnF.
Import panLang.
Import QkL Qgw Qb3 Qaw Qgz QjT QdU QaF Qcp FrameIterationWork Qa4 QbT QaG Qah Qcm Qbq QaR QQ QaH Qbz Qb6 Qac QhM Qai Qci Qaz Qb5 Qfa QlQ QJ Qab Qaj Qha QcL5 QcKX QY QN QG Qap Qa3.
Import QcI QbE Qgx.
Import BBCopy.
Import QcL6.
Import QlF BBPc.
Import QaQ Qb1 Qan QC0 Qlq QnF QJR QcKH Q6J Qpb.
Import QuW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjQN input ctxt s0 k lower head bs tx msg fence first Live(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1+1) ->Yh7 start(lower+1) ->Yii start(lower+1) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start driver head -> (Qb1.Yoe(Yc9 head) ->I(Yc9 head)) ->Yi0w start head(lower+1+1)bs tx msg fence first Live I ->Yi0v start head(lower+1+1)bs tx msg fence first(fun x=>Live x/\I x) ->forall x,live_history Live head x ->Yan Yar x=true ->lower+1+1<=clock x -> (YbZ start x/\YoA bs tx msg fence first x) /\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Move Step.
intros x Past.
induction Past as[|a b Hist IH Past Enabled Run La Lb];intros On Time.
- change(lower+1+1<=clock head)in Time.
destruct(Ycm _ _ _ U P)as(Up&Pp).
pose proof(Y4Y start(lower+1) (lower+1+1)ltac:(lia)Prologue)as Transfers.
pose proof(proj1(Ym2 start(lower+1) (lower+1+1)ltac:(lia)Auth))as Rows.
pose proof(YH5 input ctxt s0 k(lower+1+1)D(YiC _ _ Ready)Rows Transfers Up Pp head ltac:(lia)At)as Root.
split;[|exact(Seed Root)];split;[|apply Yi0j;exact Root].
pose proof(YiQE input ctxt s0 k(lower+1)D Up Pp(proj2 Auth))as Fields.
pose proof(YiQQ input ctxt s0 k(lower+1)D Up Pp(YiQB input ctxt s0 k(lower+1)D Up Pp Ready(YiQD input ctxt s0 k(lower+1)_(fun ev a H=>or_introl H)D Fields)) (YiC _ _ Ready)Rows Transfers head At Time)as Place.
refine(YfzP start(Yc9 head)Root(YdzI input ctxt s0 k(lower+1)head D Up Pp At ltac:(lia)Root Place)_).
intros ev Active;exact(YiQR input ctxt s0 k(lower+1)head ev D Up Pp Ready(YiQD input ctxt s0 k(lower+1)_(fun ev a H=>or_intror H)D Fields)Rows Transfers At Time Active:Yae head ev).
- pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock a))with(clock a-1)in Cl.
destruct(IH Enabled ltac:(lia))as((Bank&Keys) &Inv).
destruct(YaB YE YR(dec_clock a))as(j&W).
pose proof(Move a b j Past Enabled Run On La(Lb On)Time W Bank Keys Inv)as After.
exact(conj(Step a b j Past Enabled Run On(conj La Inv) (conj(Lb On)After)Time W Bank Keys)After).
Qed.
Theorem YjQO input ctxt s0 k head cut bs tx msg fence first(owns:word 64->N->Prop) (Live Aux:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yh7 start cut ->Yii start(cut+1) ->let lower:=cut+1 in w2n YG<=w2n bs ->owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 head bs tx msg fence first owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi3J start bs tx msg fence first Live ->Yi3M head lower Live ->Yi3O start head lower bs tx msg fence first Live Aux -> (forall x,live_history(packet_live Live start bs tx msg fence first)head x ->Yan Yar x=true ->lower<=clock x ->YbZ start x/\Aux x) ->forall y,live_history Live head y ->Yan Yar y=true ->lower<=clock y ->live_history(packet_live Live start bs tx msg fence first)head y/\ Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y.
Proof.
intros D start At U P Ready Auth Prologue lower Front Region Initial Tables Read Ranges Other Banks y History.
induction History as[|x y Past IH Prefix On Run Lx Ly];intros Next Low.
- split;[constructor|].
change(lower<=clock head)in Low.
unfold lower in*.
pose proof(YiQN input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof(Prologue)as Transfers.
pose proof(proj1(Ym2 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YH5 input ctxt s0 k(cut+1)D(YiC _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiQE input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiQQ input ctxt s0 k cut D U P(YiQB input ctxt s0 k cut D U P Ready(YiQD input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields)) (YiC _ _ Ready)Rows Transfers head At Low)as RootPlace.
pose proof(YfE8 start(Yc9 head)Root(YdzI input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
split;[|split;[exact(Yi1i head msg Root Seed)|]].
2:{ split;[|exact(Yi1k head Root Seed)]. exact(Yi1y head bs tx msg fence first owns Root Seed(Ya4 head(Yc9 head)bs tx msg fence first eq_refl owns Initial)). }
refine(YfRF start(Yc9 head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
assert(Time:lower<clock x)by lia.
destruct(IH On ltac:(lia))as(Hist&Full&Old&Owned&Order).
destruct(Banks x Hist On ltac:(lia))as(Buffered&Evidence).
enough(After:Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y).
{ split;[|exact After].
exact(history_next _ _ x y Hist Prefix On Run(conj Lx(conj Full(conj Old(conj Owned Order)))) (fun Now=>conj(Ly Now)After)). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Prefix))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaB YE YR(dec_clock x))as(j&W).
destruct(Other x y j Prefix On Run Next Lx Past(Ly Next)Low W Evidence Buffered Full Old Owned Order)as(Cleanup&Remaining).
pose proof(Ymi start x Yb9 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(classic(YbH(dec_clock x)y j))as[Clean|NC];[exact(proj2(Cleanup Clean))|].
destruct(YlZ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Ykn _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Pack ev rec tail(conj E(conj Cur Spill)))as((l&X) &_).
assert(Buf:Yae a ev).
{ destruct Buffered as(e&r&rest&rt&st&LiveE&_&_&_&_&Buf&_).
pose proof(proj1(proj1 LiveE))as EE;unfold YF in E,EE;rewrite E in EE;injection EE as<-;exact Buf. }
assert(Done:((Yk4 op \/w2n op=64 \/w2n op=92) \/Yfd a op \/Ynd a(w2n op)) ->xinv ev rec tail l u/\Yei a u ev rec/\Yi1s u(Yi1q msg) ->Yvm start y/\Ytc y msg/\Ys2 y bs tx msg fence first/\YuD y).
{ intros Kind(Xu&Obs&Su&OrdU).
split.
2:{ split;[exact(YzG u y msg End Su)|].
split;[|exact(YED u y End OrdU)].
refine(YCa u y bs tx msg fence first End _).
refine(Yi3H input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns D Site Kind Front Buf Arena Fetch Mi Nest X(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill))) (Ya4 x a bs tx msg fence first eq_refl owns(Tables x Lx))Region Call(YzG x a msg eq_refl Old)(YCa x a bs tx msg fence first eq_refl Owned) (YED x a eq_refl Order)_).
intros Code;exact(Read x a u op Lx Code eq_refl Site Fetch Call). }
refine(Yi3K start x y ev rec tail l Full(conj E(conj Cur Spill))ltac:(lia)_(Ygk u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros addr A;change(memory(Yj y)addr=memory x addr);rewrite End;exact(Obs addr A). }
destruct(classic(((Yk4 op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)))as[Arith|OtherOp].
{ pose proof(Tables x Lx)as Rt.
refine(Done _ _);[clear - Arith;tauto|]. exact(Yi3F input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns(Yi1q msg)D Site Arith Front Buf Arena Fetch Mi Nest X(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill))) (Ya4 x a bs tx msg fence first eq_refl owns Rt)Call(YzG x a msg eq_refl Old) (conj(YzG x a msg eq_refl Old)(YED x a eq_refl Order))). }
destruct(classic(Yfd a op))as[Test|No].
2:{ pose proof(reached_child _ _ _ _ _ _(Ycl head x Prefix) (while_body_run _ _ _ w Guard NZ Cl))as InDriver.
destruct(Yg4v _ head(dec_clock x)y(proj1 Mi)InDriver Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaB YE Ybo mid)as(j' &J').
apply(YCr(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:lower<=clock u)by(rewrite EndClock in Low;exact Low).
refine(Remaining pc u op Pc Site Fetch OtherOp Call End LocalSite TimeU NC EndClock No(Yi3N a op OtherOp No _)).
exact(Ranges x Prefix On ltac:(lia)Past a op eq_refl LocalSite Fetch). }
destruct Arena as(hp&fp&sp& (H&_) &_&Max&_).
apply(Done(or_intror(or_introl Test))).
exact(Yi1x input ctxt s0 k a u root stack ev rec tail op hp l(Yi1q msg)D Site Test Fetch Mi Nest X H Max(conj E(conj Cur(YhF x a ev rec _ eq_refl Spill)))Call(conj(YzG x a msg eq_refl Old)(YED x a eq_refl Order))).
Qed.
Theorem YjQP input ctxt s0 k lower head bs tx msg fence first(owns:word 64->N->Prop)Live(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1+1) ->Yh7 start(lower+1) ->Yii start(lower+1) ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start driver head -> (Qb1.Yoe(Yc9 head) ->I(Yc9 head)) ->w2n YG<=w2n bs ->owns(n2w 88:word 64)(w2n bs+80-88) ->Y7 head bs tx msg fence first owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns) ->Yi3J start bs tx msg fence first Live ->Yi3M head(lower+1+1)Live ->Yi3O start head(lower+1+1)bs tx msg fence first Live(fun x=>YoA bs tx msg fence first x/\I x) ->let Strong:=packet_live Live start bs tx msg fence first in Yi0w start head(lower+1+1)bs tx msg fence first(fun x=>Strong x/\live_history Strong head x)I ->Yi0v start head(lower+1+1)bs tx msg fence first(fun x=>(Live x/\live_history Live head x) /\I x) ->forall x,live_history Live head x ->Yan Yar x=true ->lower+1+1<=clock x -> (YbZ start x/\YoA bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\I x.
Proof.
intros D start Ready Auth Prologue U P At Seed Front Region Initial Tables Read Ranges Steps Strong Move Step.
assert(Banks:forall x,live_history Strong head x ->Yan Yar x=true ->lower+1+1<=clock x ->(YbZ start x/\YoA bs tx msg fence first x) /\I x).
{ intros x H On Time.
refine(YjQN input ctxt s0 k lower head bs tx msg fence first(fun x=>Strong x/\live_history Strong head x)I D Ready Auth Prologue U P At Seed Move _ x(YiN3 Strong head x H)On Time).
intros a b j Past E Run N(((La&_) &Ha) &Ia) (((Lb&_) &Hb) &Ib).
exact(Step a b j Past E Run N(conj(conj La(Yi3L Live start bs tx msg fence first head a Ha))Ia) (conj(conj Lb(Yi3L Live start bs tx msg fence first head b Hb))Ib)). }
intros x H On Time.
destruct(Ycm _ _ _ U P)as(Up&Sp).
destruct(YjQO input ctxt s0 k head(lower+1)bs tx msg fence first owns Live(fun x=>YoA bs tx msg fence first x/\I x)D At Up Sp Ready Auth(Y4Y start(lower+1) (lower+1+1)ltac:(lia)Prologue)Front Region Initial Tables Read Ranges Steps(fun a K E L=>let R:=Banks a K E L in conj(proj1(proj1 R))(conj(proj2(proj1 R))(proj2 R)))x H On Time)as(Prefix&Packet).
exact(conj(proj1(Banks x Prefix On Time))(conj Packet(proj2(Banks x Prefix On Time)))).
Qed.
End Qcy8.
Module Qcy9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QcI QjT FrameIterationWork Qa4 Qbq QaR QaH Qaz QJ Qjw QN Qap.
Import Qha QcKH Q6J.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QcPi QjB Qpb QZ Qpr.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Steps.
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Let Strong:=packet_live Live start bs tx msg fence first.
Hypothesis Move:YiHI start head cut bs tx msg fence first(payment_history Strong head).
Lemma YjQQ:Yi0w start head cut bs tx msg fence first(payment_history Strong head) (Ypx head bs msg).
Proof.
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
exact(proj1(Move x y j Past On Run Next Lx Ly Time W Bank Keys Targets)).
Qed.
  Theorem YjQR: (forall x,live_history Live head x ->Yan Yar x=true ->cut<=clock x -> (YbZ start x/\YoA bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\Ypx head bs msg x) ->forall x,live_history Live head x ->Yan Yar x=true ->cut<=clock x ->Yl x msg 32=Yl head msg 32.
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
destruct(YaB YE YR(dec_clock a))as(j&W).
split;[exact Hb|].
exact(eq_trans(proj2(Move a b j Past Enabled Run On(conj A Ha)(conj B Hb)Time W Bank Keys Targets))Cell).
Qed.
End Steps.
End Qcy9.
Module QcyA.
Import Qiu.
Import QuW Qji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas FrameIterationWork Qa4 QaR QaH Qfa QJ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 QcB QN Qa3.
Import Qqn QdY QpH Qei.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjQS(start:state 64 HostMemory.HostMemory)lower:=setter_tables_from start lower/\Yh7 start lower/\ Yii start lower/\ YiN5 start lower/\ Yrp start(lower+1) /\ Y1O start(lower+1) /\ YgY start(lower+1) /\ YwN start lower.
Import QuW Qji Qcy9 QcPi Qa4 QoF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfa QhQ QN Qei QdY Qas Qbq Qab QaR Qa4 QcO QpH.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
End QcyA.
Module QcyB.
  Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qah QQ QaH QfG QyC Qac Qai QJ QaV Qab QO1 QcB Qj5 Qfv QY QN QG Qbs QuW Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO QUI Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Q43 Qcvy Qcvz QjB QcPg QfY QJ5 QnO QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb6 Qa3 QlH.
Import Qau QYg.
Import QcwY QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw QaX Qa5 QaV QUI QY7 Qnq Qfh Qic QkT Qbx QaJ QRq.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjQT(start p head:S)lower msg:=exists child bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,QSJ.ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child/\ (exists sc,reached QG.entry_call start YcQ sc/\lower+1+1<=clock sc/\reached YcQ sc YaA p) /\ (Yj6g start head/\YbG head msg/\ Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 head)) /\ YzS head dir(w2n tx) /\YLF head dir.
Theorem YjQU input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QY7.YapU start x p msg ->YjQT start p head lower msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(ToP:reached YcQ sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP))).
assert(Shape:exists key sh q,YcQ=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj24 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(Yay _ _ _ _ ToP)as Tsc.
pose proof(YLO input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YC0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YQR input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjNN input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS& (Order&ChildLinks) &_&Ts&Dir&Later).
rewrite<-Ep in OpenS,Order,ChildLinks,Dir,Later.
destruct(Y3R input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))as(tx1&dir1&Ts1&DirS&Area).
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
End QcyB.
Module QcyC.
  Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF Qfa QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu.
Import QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QaH QT Qao QN QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QT QN QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb Qfa QN.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qfa Qnw QT.
Import Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QaM Qfa QJ QN QmJ QSN Qiz QhQ QcO Qou Qab Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfa QoF Qrb Qqn.
Import Qbz.
Import Qr3 QcSD.
Import QceX QceY Qnt Qrr Qq8 QoQ QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Qas QjT Qa4 QaR QaH Q0Q Qlr Qha QiW QcO QcB Qfv QN Qa3 Q0B Qok.
Import FrameIterationWork.
Import Qccn Qcck Qccl Qccm Qau Qccp QcfU.
Import QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ QcZC QfY QcTn Qp1 Qcu QJ.
Import BBCopy.
Import Qab QoV Qou Qhn Qbq QT Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import QcO.
End QcyC.
Module QcyD.
  Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF Qfa QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu.
Import QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB Qah QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QdW Qb8 QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qah Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import QY Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF Qac.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy Qhf QbY Qb8 QdW QdG QeW Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ Qac Qah.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb Qai Qfa QY QN QG.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qfa Qnw QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj Qab Qac Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import Qb8 QgV QdG QeW QaM QQ Qai Qfa QJ QN QG QmJ QSN Qiz QhQ QcO QUT Qac QY Qah Qou Qab Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfa QoF Qrb Qqn.
Import Qbz.
Import Qr3 QcSD.
Import QceX QceY Qnt Qrr Qq8 QoQ QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Qas QjT Qa4 QaR QQ QaH Qai Q0Q Qlr Qha QiW QcO QcB Qfv QN QG Qa3 Q0B Qok.
Import FrameIterationWork.
Import Qccn Qcck Qccl Qccm Qau Qccp QcfU.
Import QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ QcZC QfY QcTn Qp1 Qcu QJ.
Import BBCopy.
Import QY Qab QoV Qou Qah Qhn Qbq Qac QT Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG Q5Q.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import Qic QcO QY7 Q5Q QLJ QTs QNg Qk7 QcpV.
    Lemma YjQV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower+1<=clock sys ->reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Y3b Yk7 b Yon first sys ->Yj6k start sys.
Proof.
intros D start U P Systems Txs.
intros sys b first Rs Time B First(rv&mid&t&Run&Eq&Cl&Tail&Path).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M B)as Mb.
pose proof(path_mapped _ _ _ _ Mb Tail)as Mt.
destruct(Yctt t sys Mt Path)as(h&ToH&Hs&_).
assert(BH:reached YaO b Yju h).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail ToH). }
pose proof(reached_trans _ _ _ _ _ _ B BH)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct history_call_is_system as(args&Args).
assert(Hs':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)YhV)h(Yh guestFn_process_unchecked_system_transaction)sys)by(rewrite<-Args;exact Hs).
destruct(YfzA args YhV h sys Mh Hs')as(en&Ren&Fen&Entry&Cases).
destruct Cases as[->|Later].
2:{ assert(Rc:reached QG.entry_call start YgI h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq YgI YhV)h YgI h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YZD start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(Yfo start b b1(proj1 M)B B1)as<-.
assert(Origin:QUT.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
assert(RenRoot:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)en).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change Yju with(Seq YgI YhV);rewrite Args;exact Ren. }
exact(YjAX input ctxt s0 k b h args en sys(lower+1)D U P Systems Txs B Rh Origin Entry RenRoot Rs Time Later). }
assert(Rc:reached QG.entry_call start YgI h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq YgI YhV)h YgI h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YZD start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(Yfo start b b1(proj1 M)B B1)as<-.
assert(Origin:QUT.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
exact(Yj6n input ctxt s0 k b h args sys(lower+1)D U P B Origin Entry Rs Time).
Qed.
End QcyD.
Module QcyE.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QvW QGy QwE QQR Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa2 QU QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QKn QUE Qd7 QJ QaV Qab Qaj QO1 QcB Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QdC QX6 Qao.
Import alignment.
Import QhD QSJ QcvO QUI Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB QhV Qbn8 Qxj QcvP QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qaf QjX QfZ QVs QdK Qcvv QcxS QcxU QcxY QcxZ Qyq.
  Section Words.
Context {Yji:MessageWords}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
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
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygxb input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrt ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhR,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YD bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(YkX _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YrY)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem created_launched_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ fee_rows msg tx log fence head.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhr s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
destruct(Yj24 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Yce x(Yh guestFn_frame_start)en).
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
pose proof(YeV input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(Ykt en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeDj en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YrY)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(YivV Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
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
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yihb input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YihI Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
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
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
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
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
Theorem YjQW input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ YeG tx log head/\Yp6 head tx fence/\ forall i,List.In i message_offsets ->Yl head msg i=Yl p msg i.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut.
set(W:=(fun i v=>v=Yl p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct(@created_launched_journal W input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child D U P Seeds Rp Orders Open K Prep PX Store Same Snap Txs StartRun Head Cut)as(Live&Fee&St&Words).
split;[exact Live|split;[exact Fee|split;[exact St|]]].
unfold words_kept,kept_words,W in Words;exact Words.
Qed.
End QcyE.
Module QcyF.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QbS Qaa QcF QVh Qck Qag QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaG Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 QbS Qfv QY QN QG Qbs QuW Qclr Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qam QaI.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qclp Qcvw QcH8 QhD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qb0 Qbo5.
  Import Qcvy QcxS QcxU QcxY QcxZ QcyE.
  Theorem YjQX input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->setter_tables_from start(lower+1+1) ->Yh7 start(lower+1) ->Yii start(lower+1) ->reached QG.entry_call start YaA p ->YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->Ybh p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->YF head child/\Yl head child 16=Word(n2w 0) /\Yl head child 112=Word msg/\Ybh head child msg.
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
assert(Site:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(Yrl p)).
destruct(Ycm _ _ _ U P)as(Up&Pp).
assert(Prepared:forall i,List.In i[16;112;168;176] ->Yl s child i=Yl p child i).
{ apply(Yivc input ctxt s0 k(lower+1)p s child D Up Pp Setters Auth Site Layout Prep);lia. }
pose proof(Yhos input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(Snapped:forall i,List.In i[16;112;168;176] ->Yl x child i=Yl s child i).
{ destruct Snap as(snap&Snap);intros i I.
assert(Ea:eval z(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w)).
{ apply YdJ;rewrite(f_equal snd Same:globals z=globals s),<-Gl;exact Cur. }
destruct(YbQ _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
unfold Yl;rewrite<-(f_equal fst Same:memory z=memory s);apply Keep.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
pose proof(YivZ input ctxt s0 k lower x y child D U P Setters Auth Busy RX ActiveX Cut StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yl head child i=Yl p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yl;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yap _ _(proj1 active_writer_table)(start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Zero|].
split;[rewrite All by(cbn;auto);exact Link|].
destruct Links as(A&B);unfold Ybh in*.
change(theWord(Yl p child 168)=theWord(Yl p msg 152))in A;change(theWord(Yl p child 176)=theWord(Yl p msg 160))in B.
change(theWord(Yl head child 168)=theWord(Yl head msg 152) /\theWord(Yl head child 176)=theWord(Yl head msg 160)).
rewrite !All,!Words by(unfold message_offsets;cbn;auto);exact(conj A B).
Qed.
End QcyF.
Module QcyG.
    Import QVH QWR Qhx Qd6.
Import Q4A.
Import Q2U QaC Qas.
Import QSX QXN QfG QcF QVh Qag QEP QJ QT6 QvW QGy QwE QQR Qdv.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QbU QaG Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs QuW Qiu QcTo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw QhD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qb0.
Import Q43 Qcvy Qcvz QjB Qja QcPg Qjx QfY QcTj QJ5 QnO QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb1 Qb6 Qa3 QkO QlH Qez Qan.
Import Qfh Qnq QZf Qel Qau QYg.
  Import Qcwa QcxS QcxU QcxZ QcyE QcyF.
  Lemma YjQY {F}(s:state 64 F)bs msg key(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) ->Yl s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key ->w2n msg+40<=scratchStart ->Yca 20 owns key ->YjB s msg owns/\ (Yoe(Yc9 s) ->Ypx s bs msg(Yc9 s)) /\ YnF owns s.
Proof.
intros Ptr Name Place Fit Query.
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Ymx _ e r _ Ch _(spill_root(Yc9 s)e r Tag))as Eq.
injection Eq as ->.
apply YiH8;split.
+left;exists msg,key;exact(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_intror(conj Name Place))))).
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Theorem YjQZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start YaA p ->YAK start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop base ->YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p child ->YbG p msg ->Ybh p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->YzS head dir(w2n tx) ->YLF head dir ->Yj6g start head/\YbG head msg/\ Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 head).
Proof.
intros D start U P Seeds Setters Auth Transfers At Rp Orders Open Order Links Prep PX Store Same Snap Txs StartRun Head Cut Time ReadLimit CacheLayout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Ym2 start lower(lower+1)ltac:(lia)Auth)as Auth1.
destruct(YjQW input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p s z x y head child D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs StartRun Head Cut)as(Live&Fee&St&Words).
destruct(YjQX input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base p s z x y head child D U P Seeds(YiC _ _ Setters)Auth1 Transfers Rp Orders Open Links Prep PX Store Same Snap Txs StartRun Head Cut)as(Active&Height&Link112&HeadLinks).
destruct Open as(_&Names&_&_& (_&_&_& (dst&NameP&QueryP)) & (_&_&_&Place) &_).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Limit).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
destruct Live as(Reg0&Cold&Cache).
assert(Warm:YbG head msg).
{ change(w2n msg+176<=w2n(theWord(Yl head msg 152)) /\w2n(theWord(Yl head msg 152))+88<=w2n(theWord(Yl head msg 160))).
rewrite !Words by(unfold message_offsets;cbn;auto);exact Order. }
destruct(YiNq head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ base Reg0 ReadLimit Warm FloorBound)as(hp0&parts&records&zones&index&Hptr&Max&Frozen&G&ReadSpan).
set(read:=fun b len=>YeK head hp0 dir parts records zones b len \/YV index b len)in*.
set(owns:=fun b len=>base b len \/read b len)in*.
assert(Reg:YbE head bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet))by exact(conj G(proj2 Reg0)).
assert(CoverR:Yfw dir(w2n arr+128) (w2n tx)owns head).
{ exists hp0,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(ReadSpan b len Q)). }
assert(Reads:exists sel:word 64->N->Prop,Yfw dir(w2n arr+128) (w2n tx)sel head/\Yf5 sel head/\ (forall p len,sel p len ->owns p len) /\(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)).
{ exists(Yib6 head(w2n tx)owns).
split;[exact(Yib8 head dir(w2n arr+128)(w2n tx)owns CoverR CacheLayout)|].
split;[exact(Yib7 head(w2n tx)owns)|].
split;[intros q len Q;exact(proj1 Q)|].
intros q len Q;pose proof G as(h2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B q len(proj1 Q))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 Q)))). }
pose proof(YjNP input ctxt s0 k lower x y head child D U P Setters Auth Transfers At Time(reached_trans _ _ _ _ _ _ Rp PX)StartRun Head Cut Active)as Placed.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;apply Protect;left;exact I0).
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len I0;left;exact(Protect b len I0)).
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply Sub;apply YkX).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp PX))as Mx.
assert(NamesHead:YbF head log).
{ destruct(Names _ _ PX)as(Jx&Cx);destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
- rewrite(Yap _ _ CJ(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Jx.
- rewrite(Yap _ _ CC(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Cx. }
assert(Only:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as E0;exact(eq_sym E0). }
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(NameH:Yl head msg 32=Word dst)by(rewrite Words by(unfold message_offsets;cbn;auto);exact NameP).
assert(QueryH:Yca 20 owns dst).
{ destruct QueryP as(Sz&Q);split;[exact Sz|intros a I0;destruct(Q a I0)as(b&len&B0&C0);exists b,len;exact(conj(or_introl B0)C0)]. }
destruct(YjQY head bs msg dst owns ltac:(intros ev Act;rewrite(Only ev Act);exact Link112)NameH(Place dst NameP)ltac:(change(w2n Yy)with scratchStart in Limit;lia)QueryH)as(Query&Initial&Target).
destruct(YjNE head bs pl rows n bo arr tx log buf msg fence first owns(proj1 Reg)Sub Src BsKey ltac:(lia)NamesHead St(proj2 Fee)Cold)as(world&kb&X&Bundle).
assert(Protected:Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 head)).
{ refine(YiSN input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D At U P Setters Auth Transfers Time _).
intros Root Fields;exact(YiS7 head bs pl rows n bo arr tx log buf msg fence first world kb X ltac:(lia)ltac:(lia)Root Fields Bundle). }
split;[|exact(conj Warm Protected)].
pose proof(path_mapped _ _ _ _ M At)as Mh.
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,owns;cbv zeta.
split;[exact Digit|split;[exact SpPl|split;[lia|split;[lia|split;[lia|split;[exact Sub|split;[exact KeyArr|split;[exact Geo|]]]]]]]].
split.
{ intros q Visit;exact(YmC driver head _ q log(proj1 Mh)ltac:(split;vm_compute;reflexivity)Visit NamesHead). }
split;[exact(proj1 Reg)|split;[exact Query|split;[exact Initial|]]].
split;[intros ev Act;rewrite(Only ev Act);exact HeadLinks|].
split;[intros ev Act;rewrite(Only ev Act);unfold Ybn;rewrite Height;reflexivity|].
split;[exact Mh|split;[apply Cover;right;split;reflexivity|split;[exact Room|split;[exact Target|split;[exact Protected|]]]]].
split;[exact Nib|split;[exact(Yj6f start head(proj1 M)At)|split;[exact Cover|split]]].
- exact(conj(conj Reg(proj1 Fee))Placed).
- exact Reads.
Qed.
End QcyG.
Module QcyH.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG QbS QcF QVh Qag Qaq QEP QJ QT6 QvW QGy QwE QQR Qdv Qyq.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa2 QU QwB QbU QaG Qah QQ QaH QfG QyC Qac Qai QKn QUE Qd7 QJ QaV Qab Qaj QO1 QcB Qj5 QbS Qfv QY QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QdC QX6 Qao.
Import alignment.
Import QhD QSJ QcvO QUI Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJ.
Import QaE QwE QL9 QRs Q37 QWk Q3B QwB QhV Qbn8 Qxj QcvP QcvT QclO Qcli Q1l Qcx3.
Import Qaf QjX QfZ QVs QdK Qcx1 Qcx2.
  Import Qcx6 QcxS QcxU QcxY QcxZ QcyE Qyq Qcm0 Qcm1.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhR)by(rewrite(Qcf.entry_body x _ _ _ _ _ C Enter);reflexivity).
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
destruct(Y0e x y(strlit "run_precompile")args YhR ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygxb input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrt ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yap _ _ Cl(YhR,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YD bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(YkX _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))ltac:(YHa)ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::YrY)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem created_launched_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->Qyq.wrapper_packet_origin start cut YaA p msg packet ->(forall q z,reached YaA p q z ->YbF z log) ->created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child s ->reads_kept log owns tx s ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head/\ fee_rows msg owns tx log fence head.
Proof.
intros D start U P Seeds Rp Orders Origin Names StateS KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(Live:=QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J Wk Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Wk Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(Yhr s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|now rewrite Gl|exact FeeS]).
destruct(Yj24 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Yce x(Yh guestFn_frame_start)en).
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
pose proof(YeV input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(Ykt en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeDj en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::YrY)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycm _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(YivV Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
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
assert(Emit:forall rn,YVd(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yihb input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(Yhr x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YihI Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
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
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcN x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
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
pose proof(YJ _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qcf.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count WorldX))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(WorldY:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log)(set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact WorldX. }
rewrite(with_count_same rn y0 End WorldY)in Fy;exact Fy.
Qed.
End Reads.
End QcyH.
Module QcyI.
  Import QVH QWR Qhx Qd6.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaH QfG QyC Qac Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import Qcx7 QcxT Qcx4 QcxS QcxU QcxY QcxZ QcyH QcwX Qcm0 QhD Qfh Qnq Qad Qel Qau Qat Qln QaS.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjQa input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start YaA p ->YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAJ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->YDm p dir arr tx owns ->YzS head dir(w2n tx) /\YLF head dir.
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
  assert(ReadsS:YDm s dir arr tx owns).
{ destruct ReadsP as(parts&records&zones&ix&Frozen&Pieces).
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 DirF)as Pf.
pose proof TablesP as(hc&_&_&_&Phc&_&HcHi&_).
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
destruct(YjNT preparation p s(w2n hf)ltac:(cbn;tauto) (proj1 Mp)ltac:(exists hf;exact(conj Pf(conj(N.le_refl _)HfHi)))Prep)as(top&Ptop&Grow&_).
assert(Keep0:forall b len,YeK p hf dir parts records zones b len \/YV ix b len ->forall a,YC b len a ->memory s a=memory p a).
{ intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
apply Band;split;[destruct C;lia|split;[destruct C;lia|exists b,len;exact(conj Ow C)]]. }
exists parts,records,zones,ix;split.
- exact(YOy p s dir _ _ _ _ _ hf top Frozen Mp Pf Ptop Grow DomS ByteS(YjNL preparation p s(strlit "bal_accounts")None ltac:(left;reflexivity)ltac:(cbn;tauto) (proj1 Mp)Prep) (YjNL preparation p s(Yag false)None ltac:(right;left;reflexivity)ltac:(cbn;tauto) (proj1 Mp)Prep)Keep0).
- intros b len(h0&Ph0&Pc).
assert(Pe:frozen_piece p dir parts records zones ix b len).
{ exists hf;split;[exact Pf|destruct Pc as[J1|I];[left|now right]].
exact(YwP p s hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b len J1). }
destruct(Pieces b len Pe)as(Ow&Lo&Hi&Out).
split;[exact Ow|split;[exact Lo|split;[exact Hi|]]].
intros w0 q0 Lv;exact(Out w0 q0(BackS w0 q0 Lv)). }
destruct ReadsS as(parts&records&zones&ix&Frozen&Pieces).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yq item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yl in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjNV w item).
set(W:=Build_ReadPieces(fun b len=>frozen_piece s dir parts records zones ix b len \/low b len)(fun a v=>v=memory s a)w bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
set(wide:=fun b len=>owns b len \/low b len).
assert(TablesW:Y7 s bs tx msg fence first wide).
{ refine(Y4f s bs tx msg fence first owns low Tables _).
refine(YVR s bs tx msg fence first low _ OwnC _).
intros b len Pc;right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(OrdersW:YAK start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib(conj SpPl(conj PlBs(conj(fun b size I=>or_introl(Protect b size I))(conj Geo(conj BsKey(conj KeyLog(conj Room(conj Span Rest))))))))). }
assert(Mono:forall q,Yca 20 owns q ->Yca 20 wide q).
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
cbn[read_piece YR5 read_world W]in Values,WsH.
assert(Keep:forall b len,frozen_piece s dir parts records zones ix b len \/low b len ->forall a,YC b len a ->memory head a=memory s a)by(intros b len Pc a In;exact(Values b len a Pc In)).
pose proof(path_mapped _ _ _ _ Mp PX)as Mx.
pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Cz:code z=Yi)by(destruct(evaluate_invariants _ _ _ _ Store)as(_&_&_&_&_&_&Kc&_);rewrite<-Kc;exact(proj1 Mx)).
pose proof(f_equal(@globals _ _)Head:globals head=globals y)as Gh.
assert(Names:forall g,List.In g YjNI ->FLOOKUP(globals head)g=FLOOKUP(globals s)g).
{ intros g I;rewrite Gh.
rewrite(YjNL start_call x y g None I ltac:(cbn;tauto) (proj1 Mx)StartRun).
now rewrite(YjNL Yrg z x g None I ltac:(cbn;tauto)Cz Store),Gz. }
destruct TablesH as(top&_&_&_&Ptop&_).
assert(Grow:w2n hp<=w2n top).
{ assert(A0:YaK(w2n hp)(globals s))by(exists hp;split;[exact Php|change(w2n hp<=w2n Yy)in HpHi;lia]).
pose proof A0 as A1;rewrite<-Gz in A1.
pose proof(YjNT Yrg z x _ ltac:(cbn;tauto)Cz A1 Store)as A2.
destruct(YjNT start_call x y _ ltac:(cbn;tauto) (proj1 Mx)A2 StartRun)as(q&Pq&Lq&_).
rewrite<-Gh in Pq;pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
pose proof(YbJ _ _ _ _ PX)as Dp;rewrite<-DomS in Dp.
pose proof(reached_byte_order _ _ _ _ PX)as Bp;rewrite<-ByteS in Bp.
destruct(evaluate_invariants _ _ _ _ StartRun)as(Dy&_&By&_).
pose proof(f_equal(@memaddrs _ _)Head:memaddrs head=memaddrs y)as Dh.
pose proof(f_equal(@be _ _)Head:be head=be y)as Bh.
assert(AtHead:YrD head dir(w2n tx)parts records zones ix).
{ refine(YOy s head dir _ _ _ _ _ hp top Frozen Ms Php Ptop Grow _ _(Names(strlit "bal_accounts")ltac:(cbn;tauto)) (Names(Yag false)ltac:(cbn;tauto))_).
- congruence.
- congruence.
- intros b len Pc a In;exact(Keep b len(or_introl(ex_intro _ hp(conj Php Pc)))a In). }
split;[exact(YhZt _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(t0&New&_&Name&Ready).
exists t0,parts,records,zones,ix;split;[exact New|split;[exact Name|split;[exact Ready|]]].
intros v q LiveH b len Pc c n0 Seg.
destruct(YjNW s head w item LiveP WsH(fun b0 l0 I=>Keep b0 l0(or_intror I))v q LiveH)as(-> & ->).
destruct Frozen as(h&Old&_).
assert(Pp:frozen_piece s dir parts records zones ix b len).
{ exists h;split;[exact(proj1 Old)|destruct Pc as[J|I];[left|now right]].
refine(YwP s head h t0 dir parts parts records zones Old _ b len J).
intros b0 l0 J0 a In;exact(Keep b0 l0(or_introl(ex_intro _ h(conj(proj1 Old)(or_introl J0))))a In). }
exact(proj2(proj2(proj2(Pieces b len Pp)))w item LiveP c n0 Seg).
Qed.
End QcyI.
Module QcyJ.
    Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR.
Import Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qah QQ QaH QfG QyC Qac Qai QJ QaV Qab QO1 QcB Qj5 Qfv QN QG Qbs QuW Qiu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO QUI Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj.
Import Qcvv.
Import QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Q43 Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg.
Import QcwZ Qcwa Qcx7 QSJ Qcvw QaX QaV QUI QY7 Qnq Qic QkT.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyB QcxW QcxU QcxS QcxZ QcyG QcyI.
  Theorem YjQb input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->QY7.Y9O start x p msg ->Yj6g start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj24 x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YjNl input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&_&_&_&Entry&Inc&Open&_&_&_&Warm&Reads).
destruct Launch as(s&z&o&ls&rt&ch&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&_&_&_&_&_&_&_&_&_&_&PX&_).
pose proof(Y9N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct(YjQa input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs0 StartRun Head Cut Reads)as(Limit&Layout).
pose proof Open as(_&_& (_&_&_&Links&_) &_).
exact(proj1(YjQZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child D U P Seeds Setters Auth Transfers At Rp Orders Open Warm Links Prep PX Store Same Snap Txs0 StartRun Head Cut CutH Limit Layout)).
Qed.
End QcyJ.
Module QcyK.
  Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF Qfa QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu.
Import QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT Qao QN QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qai Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qai Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qzt Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qgy Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsJ QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb Qai Qfa QN QG QkT.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qfa Qnw QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qbq QaR QjW Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QbS QjT.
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
Import QgV QaM Qai Qfa QJ QN QG QmJ QSN QkT QbS Qiz QhQ QcO Qou Qab Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfa QoF Qrb Qqn.
Import Qbz.
Import Qr3 QcSD.
Import QceX QceY Qnt Qrr Qq8 QoQ QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Qas QjT Qa4 QaR QaH Qai Q0Q Qlr Qha QiW QcO QcB QbS Qfv QN QG Qa3 Q0B Qok.
Import FrameIterationWork.
Import Qccn Qcck Qccl Qccm Qau Qccp QcfU.
Import QcWd Q7m QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ QcZC QfY QcTn Qp1 Qcu QJ.
Import BBCopy.
Import Qab QoV Qou Qhn Qbq QT Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG Qj3 Q43 Q5Q.
Import panSem.
Import QuW Qiu.
Open Scope N_scope.
Import ListNotations.
Local Opaque guestAst Yi.
Import Qj3 Qic QUJ QcO QY7 Q5Q QcyB.
    Import QcyD QcyJ.
  Lemma YjQc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->Yfx start(lower+1) ->Yra start lower.
Proof.
intros D start U P Seeds Rest Setters Auth Transfers Txs.
destruct(Ycm _ _ _ U P)as(Up&Pp).
pose proof(YwI input ctxt s0 k lower D U P Seeds)as Systems.
assert(Seeds1:YbR start(lower+1))by(intros high H;apply Seeds;lia).
apply Yj6h;intros head At Time Undone.
destruct(Yj6m input ctxt s0 k lower head D Up Pp Setters Auth Transfers At Time Undone)as[Here|(x&y&p&msg&Rx&Run&Eq&Rp&Tx&Ty&Cases)];[exact Here|].
destruct Cases as[C|[I|(sys&b&first&Rs&_&Ts&B&First&Later&Packet)]].
- exact(YjQb input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time C).
- destruct(YjQU input ctxt s0 k lower x y p head msg D Up Pp Seeds1 Systems Txs Rest Setters Auth Transfers At Rx Run Eq Ty Time I)as(child&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&_&_& (Here&_) &_).
exact Here.
- exact(Packet(YjQV input ctxt s0 k lower D Up Pp Systems Txs sys b first Rs Ts B First Later)).
Qed.
End QcyK.
Module QcyL.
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
Import QfJ QLG QjW QY2 QgL QdW Qb8 Q6j QZ QT Qk4 QU Qbx QdG QdI QdZ Qwf QlD QAJ QzJ QcR Qaa Qao QaN QaI Qam QaG Qah QaJ QmG QYy QbJ QaU QcCo QQ QaH QdV Qb6 QcpT Q43 QY7 QTz Qji Qti QsO Qac Qai QcoC QhN QdC Qjr Qfa QbAo QJ Qab Qaj Qiu QcT7 Qtf Qcd Qfv QY QN QVq QG QlS QNb QjS QbAn Qk2 Qg4 Qgy QsJ QsR Qak QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQd input ctxt s0 k x y head ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yce x ->reached QG.entry_call start Yb6O head ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl x ev 112=panSem.Word msg ->Yl x msg 136=panSem.Word(n2w 0) ->evaluate(Qcd.start_call,x)=(None,y) ->Yx head=Yx y ->Y0X head.
Proof.
intros D start Site At Ev Cur Fr Floor Gap Ptr Flag0 Call End.
assert(Quiet:YiQ x msg)by(exists(n2w 0);split;[exact Flag0|now left]).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(YeV input ctxt s0 k QG.entry_call Yce x(strlit "evm_empty")D Site(or_introl eq_refl))as Empty.
assert(Tick:clock x<>0).
{ intros Zero;pose proof Call as T;rewrite evaluate_eqn in T;cbn[Qcd.start_call evaluate_body extra.OPT_MMAP]in T.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in T;[|discriminate T];rewrite Zero in T;discriminate T. }
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in Body.
assert(Inside:reached QG.entry_call start(Yh guestFn_frame_start)en).
{ assert(Enter:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh)by(exists[];auto).
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)). }
set(a:=(rec+n2w 24)%w:word 64).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Offset:w2n a=w2n rec+24)by(unfold a;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Away:Ye9 ev rec a).
{ split;[intros i I E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia)|intro E];apply(f_equal w2n)in E;rewrite Offset,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Protected:forall u t r,reached(Yh guestFn_frame_start)en prologue u ->Yj u=Yj en ->evaluate(prologue,u)=(r,t) ->Yah r ->memory t a=memory u a).
{ intros u t r Visit E Run Flow;apply(YfXA input ctxt s0 k u ev msg a r t D(reached_trans _ _ _ _ _ _ Inside Visit));try assumption.
- rewrite(f_equal globals E:globals u=globals en);exact Ev.
- lia.
- left;lia.
- unfold Yl;rewrite(f_equal memory E:memory u=memory en);exact Ptr.
- change(YiQ(Yj u)msg);rewrite E;exact Quiet. }
destruct(Y2U en z ev rec a ret Mx Empty Ev Cur Fr Gap Away Protected Body)as(Cz&Word).
pose proof(Yf9j en z ev msg ret(proj1 Mx)Ev Ptr Flag0 Body)as Count.
destruct(Yf9k _ _ Code Site)as(w&Val&Size).
assert(Data:memaddrs x a/\memory x a=panSem.Word w).
{ unfold Ybb in Val;cbn[eval]in Val;rewrite(YdJ x _ _ _ Cur)in Val.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Val;fold a in Val.
destruct(classical_dec _)as[Dom|Out]in Val;[|discriminate Val].
destruct(memory x a)eqn:Cell in Val;try discriminate Val;injection Val as<-;exact(conj Dom Cell). }
destruct Data as(Dom&Cell);right;exists w;pose proof(f_equal snd End:globals head=globals z)as G.
split;[|rewrite G,Count;exact Size].
apply(YMY head _ a _);[apply YdJ;now rewrite G|rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2 Mx);exact Dom|].
rewrite(f_equal fst End:memory head=memory z),Word;exact Cell.
Qed.
  Theorem YjQe input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->exists x y p child msg,reached QG.entry_call start Yce x/\evaluate(Qcd.start_call,x)=(None,y) /\ Yj head=Yj y/\reached QG.entry_call start YaA p/\lower<=clock x/\lower<=clock y/\ (QY7.Y9O start x p msg \/QY7.YapU start x p msg \/ (exists sys sc,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YhS sc/\Ya sc(strlit "m")msg/\ reached(Yh guestFn_process_unchecked_system_transaction)sys YaA p/\lower<=clock sys/\ (system_entry_ready start sys ->YF x child/\Yl x child 112=panSem.Word msg/\Yl x msg 136=panSem.Word(n2w 0)))).
Proof.
intros D start U P At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yj2j start head(proj1 M)At)as(x&y&Rx&Run&Eq&Tx&Ty).
destruct(Yj2H input ctxt s0 k x lower D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists x,y,p,child,msg;split;[exact Rx|split;[exact Run|split;[exact Eq|split;[exact Rp|split;[lia|split;[lia|]]]]]].
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]];[now left|now(right;left)|right;right].
destruct(Yecs input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdH _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yay _ _ _ _ Child)as Tps.
exists sys,sc;split;[exact Rs|split;[exact Rsc|split;[exact Mc|split;[exact Child|split;[lia|]]]]].
intros(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YB QG.entry_call start(lower+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YA QG.entry_call start(lower+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(YUY start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(Yj1l input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(Yhh8 input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8P input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMO p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMO p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
destruct(YbQ _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybm _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YF;rewrite Gs,Gz;exact KeyEv|].
split.
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
  Definition YjQf(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=forall sys b first,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->cut<=clock sys ->reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Y3b Yk7 b Yon first sys ->system_entry_ready start sys.
Definition YjQg(start:state 64 HostMemory.HostMemory)(cut:N):Prop:=forall head x y p msg,reached QG.entry_call start driver head ->cut<=clock head ->YmL head ->reached QG.entry_call start Yce x ->evaluate(Qcd.start_call,x)=(None,y) ->Yj head=Yj y ->reached QG.entry_call start YaA p ->cut<=clock x ->cut<=clock y -> (QY7.Y9O start x p msg \/QY7.YapU start x p msg) ->Yj6g start head.
Lemma YjQh(start s:state 64 HostMemory.HostMemory)child:Yj6g start s ->YF s child ->Y5Z(dec_clock(Yc9 s))child.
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
pose proof(YV7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior Live)as L.
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
split;[exact(Ycc s(dec_clock(Yc9 s))eq_refl Links)|split;[exact Bounds|split;[|split;[exact Fr1|exact(Ml child Ev)]]]].
exact(YeY8(Yc9 s)(dec_clock(Yc9 s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
Qed.
Theorem YjQi input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yh7 start cut ->YjQf start cut ->YjQg start cut ->Yj3u start cut.
Proof.
intros D start U P Setters Auth Later Packets s child At Time Done Root Ev Busy.
destruct(YjQe input ctxt s0 k s cut D U P At ltac:(lia))as(x&y&p&kid&msg&Rx&Run&Eq&Rp&Tx&Ty&Cases).
destruct Cases as[C|[O|(sys&sc&Rs&_&_&_&Ts&Flag)]].
- exact(YjQh start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_introl C))Ev).
- exact(YjQh start s child(Packets s x y p msg At ltac:(lia)Done Rx Run Eq Rp Tx Ty(or_intror O))Ev).
- exfalso;apply Busy.
destruct(Yj6Z input ctxt s0 k sys cut D U P Rs Ts)as(b&first&B&First&_&Ready&Next).
assert(Entry:system_entry_ready start sys)by(destruct Next as[<-|N0];[exact Ready|exact(Later sys b first Rs Ts B First N0)]).
destruct(Flag Entry)as(Act&Link&Zero).
destruct(YiQ4 input ctxt s0 k x cut D U P Setters(proj1 Auth)Tx Rx)as(ev&rec& (E&Cur&_) &Gap&_&Fr&Floor).
unfold YF in Act;rewrite Act in E;injection E as<-.
assert(MG:Yx s=Yx y)by(change(Yx(Yj s)=Yx y);rewrite Eq;reflexivity).
pose proof(YjQd input ctxt s0 k x y s kid rec msg D Rx At Act Cur Fr Floor Gap Link Zero Run MG)as Same.
exact Same.
Qed.
End QcyL.
Module QcyM.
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
Import QjW QY2 Qnd QHR QcyJ Qic QcyB QcyL QuW Qai Qfa QJ Qiu QcT7 Qtf QcO QN QG QkT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YbR start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1) ->Yh7 start lower ->Yii start(lower+1) ->YjQg start(lower+1).
Proof.
intros D start U P Seeds Systems Txs Pack Setters Auth Transfers head x y p msg At Th _ Rx Run Eq _ _ Ty[C|O].
- exact(YjQb input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th C).
- destruct(YjQU input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Pack Setters Auth Transfers At Rx Run Eq Ty Th O)as(child&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&_&_& (Packet&_) &_).
exact Packet.
Qed.
  End QcyM.
Module QcyN.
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
Import QgK Qti QEl QcyL QuW Qai Qfa QJ Qiu QcT7 Qtf QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQk input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->setter_tables_from start(cut+1+1) ->Yh7 start(cut+1) ->Yii start(cut+1) ->Yna start(cut+1) ->YXs start(cut+1) ->Yj3t start(cut+1+1) ->YjQf start(cut+1+1) ->YjQg start(cut+1+1) ->YXs start cut.
Proof.
intros D start U P Setters Auth Sites Warm Above Open Later Packets.
assert(U2:YB QG.entry_call start(cut+1+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YA QG.entry_call start(cut+1+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
pose proof(Ym2 start(cut+1) (cut+1+1)ltac:(lia)Auth)as Au.
assert(Roots:YQu start(cut+1))by(intros s Late At;exact(YH5 input ctxt s0 k(cut+1)D Setters(proj1 Auth)Sites U P s ltac:(lia)At)).
exact(Yj42 input ctxt s0 k cut D U P Roots Warm Above Open(YjQi input ctxt s0 k(cut+1+1)D U2 P2(YiC _ _ Setters)Au Later Packets)).
Qed.
End QcyN.
Module QcyO.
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
Import QgK Qnd Q6j QcyD QUJ Qic QcyK QEl QuA QcyM QcyL QcyN QuW Qai Qfa QJ QL9 Qiu QcT7 Qtf Qkc QcO QN QG Qgy QsJ QkT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Theorem YjQl input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->setter_tables_from start(cut+1+1) ->Yh7 start(cut+1) ->Yii start(cut+1) ->Yii start(cut+1+1) ->YbR start(cut+1) ->Yhg start(cut+1+1) ->Yfx start(cut+1+1) ->YqR start(cut+1) ->Yna start(cut+1) ->YXs start(cut+1) ->YXs start cut.
Proof.
intros D start U P Setters Auth Sites Transfers Seeds Pack Txs Meter Warm Above.
assert(U2:YB QG.entry_call start(cut+1+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P2:YA QG.entry_call start(cut+1+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Seeds2:YbR start(cut+1+1))by(intros h B;exact(Seeds h ltac:(lia))).
pose proof(YwI input ctxt s0 k(cut+1)D U P Seeds)as Systems.
pose proof(YjQc input ctxt s0 k(cut+1)D U P Seeds Pack Setters Auth Transfers Txs)as Heads.
assert(Later:YjQf start(cut+1+1)).
{ intros sys b first Rs Time B First Next.
exact(proj1(YjQV input ctxt s0 k(cut+1)D U2 P2 Systems Txs sys b first Rs Time B First Next)). }
exact(YjQk input ctxt s0 k cut D U P Setters Auth Sites Warm Above(Yj45 input ctxt s0 k(cut+1)D U P Seeds Heads Meter)Later(YjQj input ctxt s0 k(cut+1)D U2 P2 Seeds2 Systems Txs Pack Setters Auth Transfers)).
Qed.
End QcyO.
Module QcyP.
Import QjT Qn3 Qol QbM QaH Qm3 Qnw QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import QT QbM QJ QN Qao Qjz QcF.
Import extra.
Import Qab Q1K QZT QcF QxB QF5 Qa6.
Import ffi.
Import lemmas.
Import Qzk QvO Qa6 Qa4.
Import ProtectedGlobal.
Import QbL Qfv.
Import QhS Qdu QzD QcT0 Qa3.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qa6 QDC Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QbM.
Import SiteTracker.
Import Qjf Qjz QT QiS Qao QbBq QbBj Q9d QJ Qab Qdu QN QbtX QbtR Qa3 QQa.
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
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao Qko QU1 QbBj QbBk QbBl QbBm QbBn QbBo QbtR QbtS QbtT QbtU QbtV QbtW.
Import QaP QpC SiteEm QJ QN QT.
Import Qbtd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcoB.
Local Opaque evaluate Yi guestAst.
End QcyP.
Module QcyQ.
Import Qhz QtJ Qoa.
Import finite_map alist.
Import QN QT QJ QaH.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QgV QmJ.
Import QaMt QT QN Qa4.
Import QJ QaH Qex Qa3.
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
Import Qzk QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab QaH.
Import SourceSemantics.
Import QbL.
Import list.
Import Parameters.
Import Qfv Qao QaH.
Import QhS Qdu QzD QcT0 Qa3 QcT4 QcoB.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
End QcyQ.
Module QcyR.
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
Import Qas QaX Qab QcIH QcIJ Qau Qdu QWM Qao QN QT QbM QaH QfG QxB QJ Qacu.
Import Qfv.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
      End QcyR.
Module QcyS.
Import QceP QceM Qcd5 Qcjg Qby Qcjc Qiz QaE QcjR Qcjh QJ Qfv Qcji Qcgu QfJ QSq Q37 QRs QL9 Qkf Qcjj Qcd0 QaH Qco QwE Qas Qcjk Qckb QckV Qan Qay Qcjf QEP Qt8 QQN QT6 QGy Qdv QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ Qfv QfG Qa5 QaH Qj5 Qkq QaC QbU Qas Qhj QZ Qac Qaa Qbs QfQ Qad Qai Qah QT QN QU QaT Qau QcB.
Open Scope N_scope.
Import HostMemory.
Import QbKQ QRa Qra Qyc QcjN Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynv Yco=true.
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
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ QOF Qbv Qxb QS2 QRp Qac Qai QJ QYB QGB Qhj Qj5 Qdl Qa5 QN QG Qay Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QX8 Qkf Qag.
Import alignment.
Import HostMemory.
Import QzM Qra QTS Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf QY Qab QU Qbv Qxb Qb3W Qkf QaC Qdl QbU Qas Qt8 QfQ QaP Qbs QJ Qay QaE QZ Qiz QaH Qhj Qaa Qby Qah Qa5 QQ Qac Qad Qkq Qat Qb2.
Open Scope N_scope.
Import QchW Qyc Qcaj Qcb2 Qxj QQN.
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
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ QOF Qbv Qxb QS2 QRp Qac Qai QJ QYB QGB Qhj Qj5 Qdl Qa5 QN QG Qay Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QX8 Qkf Qag.
Import alignment.
Import HostMemory.
Import QzM Qra QTS Qan.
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
Import Qxj Qb2 QZ Qag QU QbU QTX QaX QaM QQ Qgq Qpl Qbv QxA QJ Qab Qdl QN Qbs Qba Qad Qul QDX QZ3 Qb3R.
Open Scope N_scope.
Import QaC Qbu QBa Qbs Qad Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnS Qbv QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QcU QCQ Qaf QfG QY Qah Qai QaH Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QxA QaX QZ QLQ Qa2 Qac.
Local Opaque evaluate Yi.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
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
Import Qaf QU QhS QbL QaM QcU Qa5 QaJ.
Local Opaque Yi guestAst evaluate.
Import QaC QaH Qai.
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
Import Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5N QhS.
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
Import QU QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhS QaH.
Import QbL.
Import Qgq.
Import QCQ Qbu.
Import Q5N Qaa Qbs QaC Qay QN QT QJ Qaf Qag Qbv QU QG QQ QY Qbx QaX Qa5 Qad Qac Qah QaT QZ Qan QaJ Qab Qau QLQ Qfv QfG Qa2 Qas Qpl QxA Qul.
Import ffi.
Import Qbv.
Import QY Qbx QaX Qad Qah QaT QZ.
Import Qab Qay Qau.
Import QLe QNp.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QhS QbL QaM QcU Qa5 QN QT QJ Qaf QU QG Qb0z QcCk QaJ.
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
Import QbL Qfv.
Import extra.
Import option.
Import list.
Import Qgq.
Import Qai QZ QfG.
Import QCQ Qbu.
Import Q5N QY.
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
Import Qj5 QaC Qdl Qt8 Qbv QqP QG QJ QQ QY Qah QaJ Qai QU Qad Qab QZ Qiz Qas Qaa Qac QaE Qa5 Qay QN QT Qaf Qhj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgq QaX QRp Qj5 QJ Qaf.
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
Import QT Qai QJ QY QN QG Qk7.
Import words.
Import Qk7 Qbs QaC QaH QcU Qay Qai Qaa.
Import QN QT QJ Qaf QaM Qag Qc7 Qbv QU ProtectedGlobal Qby Qav.
Import QG QQ QY Qbx QaX Qa5 Qad Qac Qah QaT QZ Qan Qhf QaJ QbY Qab Qau Qfw QaE Qa8 Qat QbL QLQ Qfv QfG QwB Qbj Qa2 Qao.
Import Qem.
Import option.
Import QbZ QaP Qdl QbU QavS QZ3 Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qbu Qba QvO.
Import QxA QTP Qul QGe Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe QaC Qas QZ QQw QLQ Qbx Qav Qbj QaE Qat Qau Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QaJ QNp QY2 Qb0x QaC QZ Qbj QQ QaH QfG Qac QJ Qab Qdl Qfv QY QN Qbs.
Import Base.
Import Qas QZ Qan Qbj QaM QfG Qaf Qfv Qau Qay Qba Qad QU Qbs QhS QcYL QcYM QaC QT Qaa Qah QQ QaH Qac Qai QJ Qab Qdl QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qdl QY7 QcoS QNp QdB Qb2 Qln Qk7.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq QaC Q8M Qas Qdv Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Qco Q0B Qok QbU QcfT Qccn Qcck Qccl Qccm QnO Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QlL QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import QaE Qay Qby.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF Qos.
Import Qoa Qa5 Qba QcU Qbj Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal Qa2.
Import QaM Qan Qah QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qaf Qav QIS QJk QG QaH QT QU Qaa Qao QN QQ QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem Qbu QRI Qwf.
Import Qad Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 Qbx QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK Quz.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qba Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qbv Qai Qoz QTO Qhl Qhx Qj7 QBa QnS QcU Qah Qfv Qul QTP Qgb QbL Qrl Qg7 Qa8 Qat Qeg.
Import QcZF Qan QbsZ.
Import QbsK Qbgc Q9e Qbis Qb2 QbRf QP8 Qa3 QcWi QzF Qos QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qay Qco Qiv QaT Qko Qdu QpN QRU Qzt QaE Qng Qas Qb5d Q9P Qbu Q9F Qb5e Qb5f QaM Q6Y QsL QCJ.
Import Qdl ProtectedGlobal.
Import Qa2 RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qaf Qa4 QaR Qab QU QaC.
Import Qao Qaa FrameIterationWork.
Import QY Qex Qag Qcu QjJ QcB Qkq Qbs Qad Q2I QQ2 QcF Qac Qbj.
Import QQ2.
Import QTK QkC.
Import Qdl.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ QnS Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QDX QKy Qpl QLG Qfw Qay QKF QEU QdB QDH QLw QaM Qa5 Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QcU Qgq QxA Qul QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qan Qv8 QDD Qbv QL7 Qby QaE QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QaC QbU QDN Qat.
Import Qit QSM QaT QjN QRz Qng QRU QcF Qdu Qbs.
Import Qa2 QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S Qbj QbRZ Qac Qbx Qah Qag QU.
Import QPa QPO Qoz Qtb QbL QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 Qaf QaMd QzF QQ Qba QCF Qcu QAx Qbu QbLV QcZG Qaa Qbz Qui Qao Qad Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qaf Qnw QpO QgU QaJ Qay QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qjl Qnd Qkj QZ Qaa Qab Qac Qgk Qfs Ql8 Qan Qgx Qa3 Qpe Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QZ QgV QsT QaM QoW QgU Qpy QmJ QcI2 Qba QSN QDh QkT Qa5 Qiz.
Import Q6g Q7v QUT Qcnu Qcnv Qsp Qcnx Qcny.
Import QaC Qas QU Qdv Qan FrameIterationWork Qa4 QaR QQ QaH Qai QqQ QhQ QoF Qrb QjB QcB QN QG Qay Qco.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QbU QfY QcTn Qp1 Qcu QJ Qse QoM QlH QoJ.
Import BBCopy QaJ.
Import QY Qab QoV Qq3 Qou Qad Qah Qhn Qbq Qac QT QnY QoI QaE Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG.
Import panSem.
Import QAF QAo QfY QcB Qk7 Q8f QXt QaH.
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
Import Qc3d QSO QbY QT Qag QU QHL Qp9 Qt9 Qan Qah QaJ QcHv QQ Qac Qai Qaf QJ QoW Qab QXx QY QN QG Qay Qby QcHy QcI2 Qk7 Q7v Q2P QK4 Qc3c QkT QZ Qiz Qa5 Q6g QUT QDz.
Import panSem.
Import QcpU QcpV.
Import panSem.
Import panSem.
Import Qfy QZK QCN QMw QWU Qeg QZL Qyo QZh QVa QaM Qc7 Qbv ProtectedGlobal Qbx QaX Qa5 Qhf Qfw Qbb Qms QBR Qln Qb2 Qh5 Qba QmM Qhl Qgv Qj7 Qh7.
Import Qay.
Import Qby Qah.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QbY Qac QaJ QdB Qab Qhj QaP QT Qag QU Qan QQ Qaf QJ QN QEL Qau Qat Qit QaE QZ Qaa Qas QG QY Qai QaT Qav Qad QDz Qt8 QPS QXt QlL QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QAo QfQ QK4 Qcpb QXe QPX Qcq4 Qtu.
Import panSem.
Import QrT Q9k.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q6Q Q9z Qic QSO QwO QoW QbY.
Local Opaque evaluate.
Import QSY Q6g QkT QzM QwO Qiz.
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
Import Qah QcI3 QQ Qai QJ Qa5 QN QG QaT QkT Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbs QaC QaH QcU Qay Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 Qbv QU ProtectedGlobal Qby Qav.
Import Parameters.
Import QG QQ QY Qbx QaX Qa5 Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qan Qhf QaJ QbY Qab Qau Qfw QaE Qa8 Qat.
Import alignment.
Import QbL QLQ Qfv QfG QwB Qbj Qa2 Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qdl QbU QavS QZ3 Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qbu Qba QvO.
Import QxA QTP Qul QGe Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import QaC Qas QZ QQw QLQ Qbx Qav Qbj QaE Qat Qau Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QbL.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qay.
Import QbL Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qan Qab QaJ QNp QY2 Qb0x.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 Ypo YhK=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb2 Qms Qdl QDX QZ3 Qxj Qcb2 Qco.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qyq Q2V QcvA QcoR QSq QcI3 QkT QGB.
Open Scope N_scope.
Import QSJ QnO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwZ Qcx9 QY7 QPT QFk QSj QOF QDh QcB Qckd Qcl0 QclR Qckw Qra QcXh QJ5 QcU QGe Qyc QclO QUp QU4 Qmq Qyq QcxC QcxD QcxJ QcxK QcxL QcxM QcxO QcxP QcxQ QcxR Qcx4 QcxT QcwY QlL Qms QnI QnO QcwX QcfT Qcx7.
Local Example deploy_index_check:keeps_key(Yag false)no_builder_init(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcxU.
  Theorem YjQm input ctxt s0 k cut(sc mid c midd:S)els lsd rtd val msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) -> (forall m0,Ya sc(strlit "m")m0 ->YbG sc m0) -> (exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\ forall t,later_words sc t ->YdG t dir(Yc2(Yic t)tx)) ->YjMk start sc cut ->Y2M sc ->Yaw sc ->YHo sc ->reached QG.entry_call start YcQ sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in follows_route Ypo YhK e YdR mid ->follows_route[seq_first;conditional_yes]YdR mid create_branch mid ->Ya mid(strlit "msg")msg ->let en:=set_locals lsd(dec_clock mid)in QJ.entry_call mid(strlit "account_deployable")YEt(Yh guestFn_account_deployable)lsd rtd ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),midd) ->cut+1+1<=clock midd ->reached create_branch mid QcU.creation_body c ->Yj c=Yj midd ->Ya c(strlit "msg")msg ->exists bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base,YNx start(cut+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall a,YC msg 176 a ->memory c a=memory sc a).
Proof.
intros D start U P WarmSc AreaSc Facts Reserve SiteLinks FeeSite Rsc Enter e Steps1 Pick Mw en EnterD RunD Time DC Same Mc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(YdH _ _ _ _ _ Steps1)as VisitMid.
pose proof(YdH _ _ _ _ _ Pick)as ToBranch.
pose proof(reached_trans _ _ _ _ _ _ At VisitMid)as Rmid.
pose proof(reached_trans _ _ _ _ _ _ Rmid ToBranch)as Rbranch.
assert(ToDep:reached create_branch mid(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]).
pose proof(reached_trans _ _ _ _ _ _ Rbranch ToDep)as Ren.
pose proof(Yay _ _ _ _ ToDep)as Tw.
pose proof(evaluate_clock _ _ _ _ RunD)as Td.
pose proof(Yay _ _ _ _ VisitMid)as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIM start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLq start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(Yfo start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yay _ _ _ _ Path0).
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ ToLoop));lia. }
destruct(Yn4 input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YAa input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YD bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YD bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(YhqL sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:YhqJ sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2E input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqf base key).
assert(Full:YaW sc bs tx msg0 fence first owns0)by exact(Yiqe sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(Yepz e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYQ _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(Yiav start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeG tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YCn sc e tx log eq_refl OwnJ)). }
pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YR1 e mid YdR msg0 ptr Ce NamedE Region Cell Steps1)as(_&Mmid&CellMid&_).
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
destruct(YjNa mid mid msg ptr Mmid CellMid ToBranch Pick)as(Zero&_).
assert(Null:Yl mid msg 24=Word(n2w 0))by(rewrite CellMid,Zero;reflexivity).
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YMQ e mid YdR packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBi key0(Reflected key0 In)e mid YdR packet fp sp Ce Arena Ordered Steps1). }
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbJ _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YBi key0(Yihe key0 H)e mid YdR packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(Y9q e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihF start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yrt;cbn;tauto)))as(Placed&ColdCache).
assert(KeyLog:w2n(YD bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YD bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YD bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
set(owns:=Yaj owns0 packet stop)in*.
pose proof(path_mapped _ _ _ _ M Rmid)as Mmap.
assert(SFrame:table_heap_frame sc mid packet stop)by(destruct Heap;constructor;assumption).
assert(PlBs0:w2n pl<=w2n bs)by lia.
assert(Incl0:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns0 b0 len)by(intros b0 len Own;exact(or_introl(or_introl Own))).
assert(ProtectBase:forall b0 len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->owns b0 len).
{ intros b0 len[R|R];[left;exact(Incl0 b0 len R)|right;exact R]. }
pose proof(Yhnk sc mid els ptr bs tx msg fence first packet stop owns0(YJ _ _(proj1 M)_ _ Rmid) (Incl0 _ _ ltac:(left;left;left;auto))Cold Full Target(proj2 Dest)Heap Room ltac:(lia)Mmid Null lsd rtd EnterD)as Operand.
assert(Src:Qyq.wrapper_packet_origin start(cut+1)(Yh guestFn_account_deployable)en msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch ToDep)))))))). }
assert(NamesMid:YbF mid log).
{ destruct(proj1 Journal)as(J1&Cap1);unfold YbF;rewrite !GKeep by(unfold Yrt;cbn;tauto);exact(conj J1 Cap1). }
pose proof(Yhnp sc mid els ptr msg packet stop Target(proj2 Dest)Heap Room Null)as Place.
pose proof(Ygz mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ eq_refl Init)as RegEn.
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
- intros k0 I;destruct I as[<-|I];[exact(GKeep(strlit "ws")ltac:(unfold Yrt;cbn;tauto))|].
apply Keys;cbn in I|-*;tauto. }
pose proof(WarmSc msg Named)as WarmS.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(LoadSame:forall u v:state 64 HostMemory.HostMemory,(forall a,YC msg 176 a ->memory v a=memory u a) ->YbG u msg ->YbG v msg).
{ intros u v K W;unfold YbG,Y8 in*.
rewrite !K by(unfold YC;rewrite Yo by lia;lia);exact W. }
assert(WarmEn:YbG en msg).
{ apply(LoadSame sc en);[|exact WarmS].
intros a(_&High);apply(table_older_words _ _ _ _ SFrame a);lia. }
destruct(YjNe(Yic en)bs pl rows n bo arr tx log buf ws dir floor msg fence first _ packet _ en RegEn(Area en Later)WarmEn FloorBound)as(extra&parts&records&zones&ix&OwnR&FrozenEn&Pieces).
set(owns1:=fun b0 len=>owns0 b0 len \/extra b0 len).
assert(Wider:forall b0 len,Yaj owns0 packet stop b0 len ->Yaj owns1 packet stop b0 len)by(intros b0 len[R|R];[left;left;exact R|right;exact R]).
assert(RegEn1:YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yaj owns1 packet stop)packet(w2n stop-w2n packet)).
{ split;[|exact(proj2 RegEn)].
apply(YVR en bs tx msg fence first _ _ OwnR);intros b0 len[[R|R]|R];[left;left;exact R|right;exact R|left;right;exact R]. }
assert(Operand1:Y3o en bs tx msg fence first(Yaj owns1 packet stop)).
{ destruct Operand as((key0&room0&K0&O0& (Sz&Q0)) &Cell0);split;[|exact Cell0].
exists key0,room0;split;[exact K0|split].
- apply(YVR en bs tx msg fence first _ _(Y4f en bs tx msg fence first _ _ O0 OwnR)).
intros b0 len[[[R|R]|R]|R];[left;left;left;exact R|right;right;exact R|left;left;right;exact R|left;right;exact R].
- split;[exact Sz|intros a I;destruct(Q0 a I)as(b0&len& [O|O] &C);exists b0,len;split;[left;exact(Wider b0 len O)|exact C|right;exact O|exact C]]. }
assert(Incl1:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns1 b0 len)by(intros b0 len Own;left;exact(Incl0 b0 len Own)).
set(watch:=fun a=>(exists b0 len,frozen_piece en dir parts records zones ix b0 len/\YC b0 len a) \/YC msg 176 a).
pose proof(proj1 RegEn)as(hpo&_&_&_&_&_&_&_&TxFence&FenceMsg&MsgFirst&_).
assert(WatchLow:forall a,watch a ->w2n pl<=w2n a).
{ intros a[(b0&len&Pc&L&_)|(L&_)];[destruct(Pieces b0 len Pc)as(_&Lo1&_)|];lia. }
assert(WatchHigh:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a[(b0&len&Pc&_&H1)|(_&H1)];[destruct(Pieces b0 len Pc)as(_&_&Hi1&_)|];lia. }
assert(WatchOwned:forall a,watch a ->exists b0 len,owns1 b0 len/\YC b0 len a).
{ intros a[(b0&len&Pc&C)|(L&H1)].
- exists b0,len;exact(conj(or_intror(proj1(Pieces b0 len Pc)))C).
- exists fence,(w2n first-w2n fence);split;[apply Incl1;right;split;reflexivity|unfold YC;lia]. }
destruct(deployment_journal_seed input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 watch D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)WatchLow Incl1 WatchOwned en midd val packet stop Operand1(Yemv sc mid els tx msg bs fence first packet stop owns0 Storage0 Cold Full(Incl0 _ _ ltac:(left;left;right;right;right;right;right;auto))Heap Room)NamesMid(Yhno sc mid els ptr msg fence packet stop Target(proj2 Dest)Empty Heap Room Null)Null Place(Yhnb mid en _ _ _ _ _ eq_refl(Yg3d sc mid bs tx msg fence first packet stop SenderRegion SFrame Room))Src Ren RunD ltac:(lia)Room Span WatchHigh RegEn1)as(SeedD&Watched).
assert(FeeMid:nonce_fee tx log fence mid).
{ destruct Owned as(world&item&_&_&_&_&G).
refine(QclO.fee_rows_growth sc mid bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
- left;right;auto.
- apply GKeep;unfold Yrt;cbn;tauto.
- exact(YK4 _ _ _ e sc eq_refl(conj FeeStart(YitW e bs tx fence Cold Storage0))). }
assert(FeeD:nonce_fee tx log fence midd).
{ exact(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)input ctxt s0 k(cut+1)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en midd val D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Src Ren Room ProtectBase BSKey KeyLog ltac:(lia) (proj1 Operand)RegEn RunD ltac:(lia) (YK4 _ _ _ mid en eq_refl FeeMid)). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)SpBs).
assert(BagE:Yqy en bs pl rows n bo arr tx log buf msg fence first).
{ destruct(Yiar e bs pl rows n bo arr tx log buf msg fence first owns0 Full Incl0 LowBs BSKey ltac:(lia) (proj1 Journal)Storage0(proj2 FeeStart) (creation_cache_frame sc e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Heap as[Hp New Align0 Span0 _ _ Dom Byte Older].
exact(YiS3 e en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Align0 Span0 Dom Byte GKeep BsLog ltac:(lia) (fun a _=>Older a)Old). }
destruct(deploy_keeps_caches input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 en midd val packet stop D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Incl1 Operand1 NamesMid Place Src Ren RunD ltac:(lia)Room Span RegEn1(Ycc mid en eq_refl(Yial e mid bs tx msg fence first packet stop owns0 Full Heap(proj1 FeeStart)))BagE(process_exit_frame start mid en bs arr tx msg fence first packet eq_refl Placed))as(RegD&LinksD&BagD&ColdD&ExitD&BackD).
assert(Digits:w2n(YD bs)+59<=w2n tx)by lia.
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,(Yaj owns1 packet stop).
split.
2:{ intros a C;pose proof C as(_&High).
rewrite(f_equal(@memory _ _)Same:memory c=memory midd),(Watched a(or_intror C)).
apply(table_older_words _ _ _ _ SFrame a);lia. }
unfold YNx.
split;[exact Nib|split;[exact SpPl|split;[exact PlBs|split;[exact(fun b0 size I=>Wider b0 size(ProtectBase b0 size I))|split;[exact(proj2 Journal)|split;[exact BSKey|split;[exact KeyLog|]]]]]]].
split;[|split;[exact Room|split;[exact Span|split;[exact Mc|]]]].
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch DC)))))))). }
split;[exact(Yhph midd c bs tx log msg fence first _ Same SeedD)|].
split;[exact(Ycc midd c Same LinksD)|split;[exact(YK4 _ _ _ midd c Same FeeD)|]].
assert(LogTx:w2n log+YP<=w2n tx)by lia.
split;[destruct BagD as(w&kb&X&Pack);exists w,kb,X;exact(YiQd midd c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BsLog LogTx Same Pack)|].
split;[exact(process_exit_frame start midd c bs arr tx msg fence first packet Same ExitD)|].
split;[exact(Ygz midd c bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Same RegD)|].
split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split;[exact Digit|split;[exact KeyBo|]]]].
pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom)as G1.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom)as G2.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom)as G3.
exact(conj G1(conj G2(conj G3(proj2 Bound)))).
Qed.
End QcyS.
Module QcyT.
Import QceP QceM Qcd5 Qcjg Qcjc Qiz QcjR Qcjh QJ Qaj Qfv Qcji Qbqi Q37 QRs QL9 Qkf Qcjj Qcd0 QaH Qco QwE Qas Qcjk Qckb QckV Qd3 Qan Qay Qcjf QEP Qt8 QQN QT6 QGy Qdv QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ Qfv QfG QaH QavW Qj5 QaC QbU Qas Qae Qac Qbs QfQ Qad Qai Qah QT QN QU QaT Qau QcB.
Open Scope N_scope.
Import HostMemory.
Import QbKQ QRa Qyc QcjN Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynv Yco=true.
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
Import QaC Qas QU Qdv QbU QlD Qah QQ Qnh Qbv Qxb Qac Qai QJ Qj5 QN QG Qay Qae Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qkf Qag.
Import alignment.
Import HostMemory.
Import QzM Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU Qbv Qxb Qb3W Qkf QaC QbU Qas Qt8 QfQ QaP Qbs Qae QJ Qay Qiz QaH Qah QQ Qac Qad Qb2.
Open Scope N_scope.
Import QchW Qyc Qcaj Qxj QQN.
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
Import QaC Qas QU Qdv QbU QlD Qah QQ Qnh Qbv Qxb Qac Qai QJ Qj5 QN QG Qay Qae Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qkf Qag.
Import alignment.
Import HostMemory.
Import QzM Qan.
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
Import Qxj Qb2 Qag QU QbU QTX QaX QaM QQ Qgq Qpl Qbv QJ Qab QN Qae Qbs Qba Qad.
Open Scope N_scope.
Import QaC QBa Qbs Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qaj Qbv QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QcU QCQ QfG QY Qah Qai QaH Qf0 Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qnh QaX QLQ Qa2 Qac QavW.
Local Opaque evaluate Yi.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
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
Import QU QhS Qf0 QbL QaM Qaj QcU QdV QaJ.
Local Opaque Yi guestAst evaluate.
Import QaC QaH Qai.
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
Import Qnh Qfv QfG.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5N QhS.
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
Import QU QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhS QaH.
Import QbL.
Import Qgq.
Import QCQ.
Import Q5N Qbs QaC Qay QN QT QJ Qag Qbv QU QG Qaj QQ QY QaX Qae Qad Qac Qah QaT Qan QaJ Qab Qau QLQ QdV Qnh Q7k Qfv QfG Qa2 Qas Qf0 Qpl.
Import ffi.
Import Qbv.
Import QY QaX Qae Qad Qah QaT.
Import Qab Qay Qau.
Import QLe QNp.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QhS Qf0 QbL QaM Qaj QcU QdV QN QT QJ QU QG Qb0z QcCk QaJ.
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
Import QU Qf0.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import extra.
Import option.
Import list.
Import Qgq.
Import Qai Qnh QfG.
Import QCQ.
Import QdV Q5N QY.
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
Import Qj5 QaC Qt8 Qbv QqP QG QJ QQ QY Qah QaJ Qai QU Qad Qab Qiz Qas Qac Qay QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdV Qgq QaX Qj5 QJ.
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
Import Qbs QaC QaH QcU Qay Qai.
Import QN QT QJ QaM Qag Qc7 Qbv QU ProtectedGlobal Qav.
Import QG Qaj QQ QY QaX Qae Qad Qac Qah QaT Qan Qhf QaJ QbY Qab Qau Qfw Qa8 QbL QLQ QdV Qnh Q7k Qfv QfG QwB Qbj Qa2 Qao.
Import Qem.
Import option.
Import QbZ QaP QbU QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qf0 Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qba QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe QaC Qas QQw QLQ Qav Qbj Qau Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbL QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QdV QaJ QNp Qb0x QaC Qbj QQ QaH QfG Qnh Qac QJ Qab Qaj Qfv QY QN Qae Qbs.
Import Base.
Import Qas Qan Qbj QaM QfG Qnh Qfv Qau Qay Qba Qad QU Qbs QhS QcYL QcYM QaC QT Qah QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qb2 Qln.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq QaC Q8M Qas Qdv Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Qco Q0B Qok QbU Qd3 QcfT Qccn Qcck Qccl Qccm Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import Qay.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa QsO Qba QcU Qbj QG6 Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3 Qf0.
Import Qaj.
Import Qgb.
Import ProtectedGlobal Qa2.
Import QaM Qan Qah QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qav QIS QJk QG QaH QT QU Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem QRI.
Import Qad Qae Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QdV QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk Qf0 QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK Quz.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qba QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qbv Qai Qoz QTO Qhl Qhx Qj7 QBa QnS QcU Qah Qfv Qnh QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF Qan QbsZ.
Import QbsK Qbgc Q9e Qbis Qb2 QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui QcQT Q8s Qay Qco Qiv QaT Qko Qdu QpN QRU Qzt Qng Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import Qa2 RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab QU QaC.
Import Qao FrameIterationWork Qaj.
Import QY Qex Q8i Qag Qcu QjJ QcB Qbs Qae Qad Q2I QQ2 QcF Qac Qbj.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ QnS Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy Qpl QLG Qfw Qay QKF QEU QdB QDH QLw QaM Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT Qf0 QcU Qgq QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qan Qv8 QDD Qbv QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QaC QbU QDN.
Import Qit QSM QaT QjN QRz Qng QRU QcF Qdu Qbs.
Import Qa2 QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S Qbj Qae QbRZ Qac QdV Qah Qag QU.
Import QPa QPO Qoz Qtb QbL QBG Qaj.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ Qba QCF Qcu QAx QbLV QcZG Qbz Qui Qao Qad Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QaJ Qay QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj Qab Qac Qgk Qfs Ql8 Qae Qan Qa3 Qpe Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QsT QaM QgU Qpy Qae QmJ QcI2 Qba QSN QDh QkT Qiz.
Import Q6g Q7v QUT Qcnu Qcnv Qsp Qcnx Qcny.
Import QaC Qas QU Qdv Qan FrameIterationWork Qa4 QaR QQ QaH Qai Qaj QqQ QhQ QoF Qrb QjB QcB QN QG Qay Qco.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt Qd3 QiW QbU QfY QcTn Qp1 Qcu QJ Qse QoM QlH QoJ.
Import BBCopy QaJ.
Import QY Qab QoV Qq3 Qou Qad Qah Qhn Qbq Qac QT QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG.
Import panSem.
Import QAF QfY QcB Q8f QXt QaH.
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
Import Qc3d QSO QbY QT Qag QU QHL Qp9 Qt9 Qan Qah QaJ QcHv QQ Qac Qai QJ Qab QXx QY QN QG Qay QcHy QcI2 Q7v Q2P QK4 Qc3c QkT Qiz Q6g QUT QDz.
Import panSem.
Import QcpU QcpV.
Import panSem.
Import panSem.
Import Qfy QZK QCN QMw QWU Qeg QZL Qyo Qaj QZh QVa QaM Qc7 Qbv ProtectedGlobal QaX Qhf Qfw Qbb Qms QBR Qln Qb2 Qh5 Qba QmM Qhl Qgv Qj7 Qh7.
Import Qay.
Import Qah.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QbY Qac QaJ QdB Qab QaP QT Qag QU Qan QQ QJ QN QEL Qau Qit Qas QG QY Qae Qai QaT Qav Qad QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QfQ QK4 Qcpb QXe QPX Qcq4 Qtu.
Import panSem.
Import QrT Q9k.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q6Q Q9z Qic QSO QR3 QbY.
Local Opaque evaluate.
Import QSY Q6g QkT QzM Qiz.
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
Import Qah QcI3 QQ Qai QJ QN QG QaT QkT Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbs QaC QaH QcU Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 Qbv QU ProtectedGlobal Qav.
Import Parameters.
Import QG Qaj QQ QY QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import Qan Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QLQ QdV Qnh Q7k Qfv QfG QwB Qbj Qa2 Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP QbU QavS Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qf0 Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qba QvO.
Import QTP Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import QaC Qas QQw QLQ Qav Qbj Qau Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbL QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qay.
Import QbL QdV Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QaJ QNp Qb0x.
Local Opaque Yi guestAst.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 Ypo YhK=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfN=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb2 Qms Qxj Qco.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qyq Q2V QcvA QcI3 QkT.
Open Scope N_scope.
Import QSJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwY Qcl4 Qcl5 Qcl6 Qclh Qckw QceW Qcm6 Qclk QRa QcU QDh QGy QJ5 QclO QY7.
Import QU4 Qyq QcxD QcxL QcxM QcxO QcxP QcxQ QcxR QcxS QFe.
  Theorem YjQn input ctxt s0 k cut(c w o t:S)lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->base b size) ->YbX bs tx log bo arr floor ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->Qyq.wrapper_packet_origin start cut QcU.creation_body c msg packet ->reached QG.entry_call start QcU.creation_body c ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Ya c(strlit "msg")msg ->YDo c bs tx log msg fence first base ->Yaw c ->nonce_fee tx log fence c ->Yqy c bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start c bs arr tx msg fence first packet ->YbE c bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet(w2n stop-w2n packet) ->caller_path(YoX(strlit "process_message"))Yfp w QcU.creation_body c ->let en:=set_locals lw(dec_clock w)in reached Yfp w Yco en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Yco en YaA p ->cut+1<=clock p ->Yaw p.
Proof.
intros D start U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Root Room Span Name J0 Ln FeeC Bag Before Reg AtBind en WP Men Ro MO Mo Ent Run p EP Time0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(Yay _ _ _ _ WP)as Tw.
pose proof(Yay _ _ _ _ EP)as Tp.
assert(SiteTime:cut<=clock w)by(change(clock en)with(clock w-1)in*;lia).
assert(Ren:reached QG.entry_call start Yco en)by exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ AtBind)WP)).
destruct(creation_prefix_registered input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(InitEn&LinksEn).
destruct(creation_prefix_caches input ctxt s0 k cut c w en msg packet bs pl rows n bo arr tx log buf fence first base stop D U P Src Name J0 Ln BsLog ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 InitEn) (Protect _ _(or_intror(conj eq_refl eq_refl)))Span Before)as(BagEn&ColdEn&PlacedEn&PrefixBack).
pose proof(creation_prefix_fee input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo BSKey KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeC)as FeeEn.
pose proof(proj1 InitEn)as(top&_&_&_&HpStop&Align&Max&BsTx&TxFence&FenceMsg&MsgFirst&TopFirst&_).
  assert(MsgLow:w2n msg+176<=scratchStart).
{ change(w2n Yy)with scratchStart in Max;lia. }
assert(U1:YB QG.entry_call start(cut+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YA QG.entry_call start(cut+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
assert(Tt:cut<=clock t)by(change(cut+1<=clock t)in Time0;lia).
destruct(Y17 input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt)as(Captured&Lay).
destruct(YTc input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y58 ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbN key0 _(YbK key0 10)YfN Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
assert(HF:table_heap_frame en p top top).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbJ _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Max;lia. }
exact(YuA en p bs tx msg fence first base top top(proj1 InitEn)HF LinksEn).
Qed.
End QcyT.
Module QcyU.
Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU Qah QQ QaH QfG QyC Qai QJ Qab QO1 QcB Qj5 Qfv QY QN QG Qbs Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg QcwY QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw QaX Qa5 QY7 Qnq Qic QkT Qbx QaJ QRq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcx9 QcxS QcxU QY7 QcD QcxV Qcx4 QcwY Qcx8 QnI Qln Qau QcxW QcyS QcyT.
  Theorem created_launch_links input ctxt s0 k lower(x p:state 64 HostMemory.HostMemory)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock x ->QY7.Y9O start x p msg ->exists sc c child bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcQ sc/\lower+1+1<=clock p/\reached YcQ sc YaA p/\ YNx start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall b len,base b len ->wide b len) /\ YAJ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yaz p v q ->Yaz c v q) /\ (forall a,YC msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YC b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\ Yaw p/\(forall a,YC msg 176 a ->memory c a=memory sc a) /\Ya sc(strlit "m")msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yay _ _ _ _ EP)as T1.
pose proof(Yay _ _ _ _ WP)as T2.
pose proof(Yay _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(Qkp.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yay _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YLO input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YC0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjQm input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YQR input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y3R input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WordsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
pose proof(YjQn input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as LinksP.
rewrite<-Ep in LinksP.
destruct(YjNd input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as(wide&Inc&OpenS&Back&Msgs&Keeps).
rewrite<-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,child,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
exact(conj Rsc(conj TimeP(conj ToP(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj LinksP(conj WordsC Msc))))))))))).
Qed.
End QcyU.
Module QcyV.
Import QdB Qms QcCo QcoO Qbs QaH Qai Qaa.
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
Import QG Qam QQ QY Qbx Qgy QaX.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qhf QaJ QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qfv QfG QhN QaG Qao.
Import QVq Qcd Qem.
Import extra.
Import option.
Import QbZ QaP Qas Qt8.
Import SiteTracker QaN QaI.
Import asm.
Import list.
Import alist.
Import QcF.
Import QhS Qa3 Qa6 Qbb Qhl.
Import QfR Qgn Qgb QBa QvO.
Import QTP Q6j Qaa QaN QaI Qam QcCo QhN QVq QYy Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qbx Qau Qbs Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbL QsJ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QaJ QNp QY2 Qb0x QZ QQ QaH QfG Qac QJ Qab Qfv QY QN Qbs.
Import Base.
Import Qas QZ QaM QfG Qfv Qau QaI Qam QaN QhN Qbs QhS QVq QcYL QcYM QT Qaa QaG Qah QQ QaH Qac Qai QJ Qab Qcd QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qas QZ QaG Qai Qau QQ QhS Qab QN QT QJ Qcd QaH QG QY7 QcoS Q6j Qaa QaN QaI Qam QhN QVq QYy QNp Qao QcCo Qcoc Qcod.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QTz.
  Theorem YjQo input ctxt s0 k lower(x:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yce x ->lower<=clock x -> (forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->system_entry_ready start sys) ->exists p msg,Y9O start x p msg \/YapU start x p msg \/exists child,YF x child/\Yl x child 112=panSem.Word msg/\Yl x msg 136=panSem.Word(n2w 0).
Proof.
intros D start U P Rx Tx AllReady.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yj2H input ctxt s0 k x lower D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
exists p,msg.
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]];[now left|now(right;left)|right;right].
destruct(Yecs input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdH _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yay _ _ _ _ Child)as Tps.
destruct(AllReady sys Rs ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yl in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(U1:YB QG.entry_call start(lower+1))by(intros q a f args b ls sh C0 S A E B;exact(U q a f args b ls sh C0 S A E ltac:(lia))).
assert(P1:YA QG.entry_call start(lower+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
destruct(Yhh8 input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd8P input ctxt s0 k lower p D U1 P1 PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMO p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMO p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfH(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
destruct(YbQ _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybm _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
exists child;split;[unfold YF;rewrite Gs,Gz;exact KeyEv|split].
- transitivity(Yl s child 112);[|exact Ks].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yl s msg 136);[|exact Flag].
unfold Yl;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QcyV.
Module QcyW.
Import QcpR Qiu QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG Qaa QcF QVh QEP QJ Qca QT6 QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QU QaG Qah QQ QaH Qdg QfG QyC Qac Qai Qbm QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QhD QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaN Qam QaI QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qcvw QhD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg QcwY QcwZ Qcwa Qcx7 QcvA QSJ Qcvw QaX QY7 Qnq Qic QkT.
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
Import QcI3 Qas QaX Qab QcIH QcIJ Qau Qdg Qdu QWM Qao QaI QaN Qam QZ QU Qac QQ QG QN QT Qaqr QaG Qbm Qah QY Qai QbM QaH QfG Qfa QxB Qca QJ Qaa Qacu Qaj.
Import Qazp Qf0 QCQ QcIj Qfv QhD Qaz Qap.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import QcI3 Qfa QN QG QkT QQ Qah Qai Qdg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSJ QY7 QcxU QcxS Qic QGy QcI3 QcyU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YjQp input ctxt s0 k lower(x:state 64 HostMemory.HostMemory)p s o child t msg ls rt rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->setter_tables_from start(lower+1) ->Yh7 start lower ->lower<=clock x ->reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrg,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->YH child ->w2n rec+104<=w2n child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x child 112=panSem.Word msg.
Proof.
intros D start U P Se Auth Time Rp Prep Tx Ro Msg Ep Enter Run(z&Store&Same&w&V)Fr Gap Cur.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(U':YB QG.entry_call start(lower+1)).
{ intros q v f args b l h A B C E T;exact(U q v f args b l h A B C E ltac:(lia)). }
assert(P':YA QG.entry_call start(lower+1)).
{ intros tag v a b A T;exact(P tag v a b A ltac:(lia)). }
assert(Lp:lower<=clock p)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
assert(Lt:lower<=clock t)by(rewrite Ep in Lp;exact Lp).
destruct(Yhrt input ctxt s0 k o ls rt t child lower D U' P' Ro Enter Run Lt msg Msg)as(Ptr&Ext&Ev&cr&Cp&Gp).
assert(Pa:YF p child)by(rewrite Ep;exact Ev).
assert(Pc:FLOOKUP(globals p)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Ep;exact Cp).
assert(Pv:Yl p child 112=panSem.Word msg)by(rewrite Ep;exact Ptr).
assert(Site:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(Yea1 p)).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
assert(Sv:Yl s child 112=panSem.Word msg).
{ destruct(Qaz.YaB YE preparation p)as(cost&Work).
destruct(YCC p s cost(proj1 Mp)Prep Work)as[(E&_)|(en&u&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- unfold Yl;rewrite(f_equal fst E:memory s=memory p);exact Pv.
- pose proof(path_mapped _ _ _ _ Mp Visit)as Me.
assert(A:YF en child)by(unfold YF;rewrite(f_equal snd In:globals en=globals p);exact Pa).
assert(L:Yl en child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst In:memory en=memory p);exact Pv).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn en child _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Off:w2n(child+n2w 112)%w=w2n child+112)by(apply Yo;pose proof(proj1 Cells);lia).
assert(CutU:lower<=clock u)by(pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Prep Call);lia).
pose proof(Yj6P input ctxt s0 k lower D U' P' Se(proj2 Auth)p en child cr Site Lp Pa Pc Fr Gp Visit In(ex_intro _ value(ex_intro _ u(conj Call CutU))))as Keep.
unfold Yl;rewrite(f_equal fst Out:memory s=memory u).
rewrite(YdyD en u child msg value(child+n2w 112)%w Me A L Cells Ext ltac:(pose proof(proj1 Fr);lia)ltac:(lia)Keep Call);exact L. }
destruct(Ybm _ _ _ _ Store)as(_&G);rewrite G in Cur.
destruct(YbQ z x _ _ _ _(YdJ z _ rec 24 Cur) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
unfold Yl;rewrite Keep;[rewrite(f_equal fst Same:memory z=memory s);exact Sv|].
intros E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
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
    End QcyW.
Module QcyX.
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
Import QjI QeF Qbw QaD QT QU Qao Qah QQ QbM Qbd QQf Qdc Qac Qaf QRr QJ QgT Qab QhJ QnN QY QaK QN QtL QG QaT Qaiu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QSp.
Import QgT QaD.
  Theorem YjQr {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YHx true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n a ->Qn9.YUK root start a ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")(YnI(Yh guestFn_get_account_optional))s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yi3z true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(Yda9 s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start(YnI(Yh guestFn_get_account_optional))u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(Qn9.YEQ s u key Addr Mark)as Au.
destruct(Yze _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- rewrite<-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yi3z false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(readable_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(Yda9 mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Qn9.Yf3e root start marked last key value a bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark(Qn9.YEQ mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite<-FirstMark;change(memory(Yj t)a=memory(Yj u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
Theorem YjQs input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,YHx true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->Qn9.YUK(Yh guestFn_get_account)s addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Yd7y input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YwS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YwS;exact(reached_root _ _)).
destruct(YLE _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(readable_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
assert(Ms:mapped s)by(refine(path_mapped _ _ _ _ _ Root);split;[exact C|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
exact(YjQr _ s en mid key v addr bs pl rows n bo arr tx log builder msg fence first Ms Visit Ren Phase Key Floor Witness Get).
Qed.
End QcyX.
Module QcyY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QgL QbfF Qb3 QEj QT QbLa QU QaE QQ Qa9 Qac QEf Qeh Qab Qaj QeX QbMU QbMT QaK QN Qay Qby QaT QdJ Qkh Qa0 QE7.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QlS Qbkt QcIW.
  Theorem YjQt {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya en(strlit "addr")ca ->YhQ en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec) /\ Ycb en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ Ycb en st bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Warm);split.
- exact(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(YtW u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Warm a High). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Warm).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygsr en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yoh en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
intros a High.
rewrite(Yfqc en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Warm a High).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6D u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgSr u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
intros a High;rewrite Keep by exact High;exact(Warm a High). }
exact(Y2x en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(fun _ _=>eq_refl))))))).
Qed.
End QcyY.
Module QcyZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q6Z Q9Q Qaq.
Import QbZE Qbi3 Qbi5 Qbfg QFl Qb3 QcF Qan Qah Quh Qm2 QbM QfP QbMg Qai QdK Qaf QY QG Qak Q2Q QbZM Qbi4 QbfG QbfF QbZA QT QEd QU QaE QQ Qa9 Qac QJ Qab QbMU QN Qdf Qay Qby QaT QE7 QbMW.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Qn9 Q96 QZ Qao Qbm QaG QdC Qyt Qjz QcF QcQ Qzv.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QTp Q5M Qbj.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydar en caller site args msg(proj1 M)At Here(YYO en ev msg E(Ycn en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydam en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydom caller _ _ from(Ybg _ _ _ _ Msg)A) |exact(Ydom caller _ _ to(Ybg _ _ _ _ Msg)B)].
Qed.
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeZ get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import Qbs QcIc QcIe QbZO Qlw QlS QcIg QcIS QcIa Qb3 QDG QcIX QcIf QbMf QcyX QcyY.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Theorem YjQu {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Yos tx sender \/YhQ z bs tx msg fence first sender) -> (Yos tx recipient \/YhQ z bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached move en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(YnC en z move commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Yos tx key \/YhQ z bs tx msg fence first key)).
{ destruct(YLr en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgSX z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(_&_&_&_&High&_);exact High.
- destruct(YjQt z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(_&_&_&_&_&High);exact High.
Qed.
Theorem YjQv input ctxt initial k en fin value lower a bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcG bs sender \/YhQ en bs tx msg fence first sender) -> (YcG bs recipient \/YhQ en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->scratchStart<=w2n a ->YUK move en a ->R fin/\Ycb en fin bs tx msg fence first/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ Ycb en x bs tx msg fence first/\memory x a=memory en a).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yftu en fin P value M(conj Live(conj(fun X V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Pass&Word).
refine(conj(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables)(conj _ _)).
+intros X V;exact(proj1(YgPk x y bs tx msg fence first Same Domain Byte X(Pass X V))).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Pass&Word)Frame Upper _ _.
refine(conj(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)(conj _ _)).
+intros X V;exact(proj1(Yxh x y bs tx msg fence first hp top Frame X(Pass X V))).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Pass&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Pass X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcG bs key \/YhQ z bs tx msg fence first key)).
{ destruct(YO7 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yoh en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yoh en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Wz:YUK account z a).
{ intros u w rv In Body;exact(Witness u w rv(reached_trans _ _ _ _ _ _ Seen In)Body). }
assert(Out:R y/\Ycb z y bs tx msg fence first/\memory y a=memory z a).
{ destruct Safe as[K|K].
- destruct(YWd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
exact(conj Post(conj Own(YjQs input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first D Visit(proj1 Tz)key(or_introl(Yfts z bs pl rows n bo arr tx log builder msg fence first key Tz K))Addr High Wz Run))).
- destruct(Yhrp input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Own&_).
destruct(Ygsd z bs tx msg fence first key K(proj1(proj2 Tz)))as(Tx&Bl).
exact(conj Post(conj(fun X V=>proj1(Own X V))(YjQs input ctxt initial k z y v a bs pl rows n bo arr tx log builder msg fence first D Visit(proj1 Tz)key(or_intror Tx)Addr High Wz Run))). }
destruct Out as(Post&Own&Warm).
exact(conj Post(conj(fun X V=>Own X(Oz X V))(eq_trans Warm Word))).
- intros u last rv Seen(Ready&Pass&Word)Run.
assert(Lift:forall key,YcG bs key \/YhQ en bs tx msg fence first key ->Yos tx key \/YhQ u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yoh en u _ _ _ _ _ _ Pass K)]. }
destruct(Yhrf en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Own&_).
pose proof(YjQu en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as Upper.
exact(conj New(conj(fun X V=>Own X(Pass X V))(eq_trans(Upper a High)Word))).
Qed.
Theorem YjQw input ctxt initial k lower en r fin ev msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->YhrV en msg ->forall a,scratchStart<=w2n a ->Yeq(w2n a)(globals en) ->YxF en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&sender&recipient&Live&Sponge&From&To&SR&RR&Order&Buf&Before&After&Log&Cap)a High Cursor site s args body ls rt Visit Here Enter outcome t Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2n en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m bs pl rows n bo arr tx log builder msg fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(T:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YUK move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(Yftx input ctxt initial k en u y rv a lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
assert(Lift:forall key,YcG bs key \/YhQ en bs tx msg fence first key ->YcG bs key \/YhQ m bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(Yoh en m _ _ _ _ _ _ _ K)].
intros X H;exact(YTe en m _ _ _ _ _ X H Same Dom(reached_byte_order _ _ _ _ Visit)). }
exact(proj2(proj2(YjQv input ctxt initial k m t v lower a bs pl rows n bo arr tx log builder msg fence first sender recipient D At Initial U P Run T Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(now rewrite G)Before After ltac:(now rewrite G)ltac:(now rewrite G)High Witness))).
Qed.
End QcyZ.
Module Qcya.
Import QVH QWR Qhx.
Import Q4A.
Import Q2U Qas.
Import QSX QXN QfG QcF QVh QEP QJ QT6 QGy QwE QQR QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH QfG QyC QJ Qab QO1 QcB Qj5 Qfv QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao.
Import alignment.
Import QSJ QcvO Q2V QQR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwE QRs Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qcvv QcvP Qcvw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 QlH.
Import Qau QYg QcwZ Qcwa Qcx7 QSJ Qcvw QaX QY7 Qnq.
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
Import Qas QaX Qab QcIH QcIJ Qau Qdu QWM Qao QN QT QbM QaH QfG Qfa QxB QJ Qacu.
Import Qfv.
Import alignment.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qfa QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSJ QY7 QcxU QcxS QGy QcyU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyW.
  End Qcya.
Module Qcyb.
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
Import QPa QG QPO Qoz Qaq Qtb QbL Qao QxG QBG.
Import list.
Import Qav.
Definition YjQx(args:list(exp 64)):=match args with|[a;panLang.Const w;c;d;e;f;g;h]=>bool_decide(w=n2w 1 \/w=n2w 2)|_=>false end.
Definition YjQy(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "start_child")&&negb(YjQx args)|_=>false end.
Definition YjQz(_:mlstring):=true.
Example start_argument_table:forallb(YaF YjQy YjQz)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjR0 args:YjQx args=true ->exists a w c d e f g h,args=[a;panLang.Const w;c;d;e;f;g;h] /\(w=n2w 1 \/w=n2w 2).
Proof.
destruct args as[|a[|b more]];try discriminate;destruct b;try discriminate.
destruct more as[|c[|d[|e[|f[|g[|h[|x rest]]]]]]];try discriminate.
intro H;apply bool_decide_spec in H;eauto 12.
Qed.
Theorem YjR1 {F}(start s:state 64 F)p args b ls rt:code start=Yi ->reached QG.entry_call start p s ->YN p(strlit "start_child")args ->QJ.entry_call s(strlit "start_child")args b ls rt ->exists kind,Ya(set_locals ls(dec_clock s))(strlit "kind")kind/\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros C At Here(vs&A&L&Tick).
pose proof(YaU YjQy YjQz start_argument_table QG.entry_call start p s C eq_refl At)as Good.
assert(Shape:YjQx args=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(YjQx args)=false)in Good;apply negb_false_iff in Good;exact Good. }
destruct(YjR0 _ Shape)as(a&w&c&d&e&f&g&h& -> &K).
cbn[extra.OPT_MMAP eval]in A;repeat match type of A with context[eval s ?x]=>destruct(eval s x)in A;[|discriminate A]end;injection A as<-.
unfold lookup_code in L;rewrite(YJ _ _ C _ _ At),Yb6k in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists w;split;[reflexivity|exact K].
Qed.
End Qcyb.
Module Qcyc.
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
Import QT QN QU QaZ QdL.
Import asm.
Import Qqo Qa1 Qax Qam QaI QaN Qa6 Qmk.
Import QZ Qkb Qj4 QaO QfR.
Import alignment.
Import QsL QaA Qtb QlV.
Import Qax Qc5 Qkb ProtectedGlobal QdF QpZ Qak.
Import QCA Qhh Qrv QaM QJ QN QU QT Qam QaI Qao Qa6 Qa1 QaN Qn8.
Import extra.
Import Quu QCA Qhh Qrv QaM QJ QN QU QT Qam QaI Qao Qa6 Qa1 QaN Qn8 QlV QZ QaA Qc5.
Import Base.
Import Parameters SourceSemantics.
Import QlV Qhh QT Qao QCA Qrv Qaf Qgv QJ Qab Qc9 QN QG Qak QaA Qn8 Quw QDy.
Import Qp4 Quu QaNN QcHL Qcyb QMi QcHJ QaO Qc5 QaH Qs0 Qav QcC QaX QeE.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YjR2 {F}(s t:state 64 F)rec kind msg ret:Ya s(strlit "rec")rec ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaXW,s)=(Some(panSem.Return ret),t) ->Yl t rec 16=panSem.Word kind.
Proof.
intros R K M E;unfold YaXW,YaMg in E.
unfold Ya in R,K,M.
do 2(let u:=fresh "u" in destruct(YcV _ _ _ _ _ _ E)as(u&Store&Tail);destruct(Ybm _ _ _ _ Store)as(L&Gl);rewrite<-L in R,K,M;clear E Store L Gl;rename Tail into E).
destruct(YaXX 16(Var Local(strlit "kind"))_ _ t ret rec kind R K E)as(v&Lv&_&Wv&_&E1).
rewrite<-Lv in R,M.
destruct(YaXX 40(Var Local(strlit "msg"))_ _ t ret rec msg R M E1)as(w&_&_&_&Ow&E2).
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
destruct(Ybc _ _ _ _ _ _ _ _ B)as(vs&pc&ls&sh&val&u&last&_&_&New&Tail& ->).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&b&loc&shape&rv&a&final&Args&L&Alloc&Body& ->).
injection Args as<-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,Yz5 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(Yzm(n2w 104)alloc_entry _ _ Cu eq_refl Alloc)as(old&fp&_&Fp&Below&_& -> &_&Gl).
set(rec:=YqL(n2w 104)old)in*.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:Ya entry(strlit "rec")rec)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya entry(strlit "kind")kind)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K0).
assert(M:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M0).
destruct(Yrk _ _ _ entry final _ Body)as(vv&pp&ll&ss&value&cleared&_&Lookup&Zero&Finish).
pose proof(Yak _ _ _ _ _ _ _ _ _(Ca:code entry=Yi)YYE Lookup)as ->.
pose proof(YbSW(set_locals ll(dec_clock entry))cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:Ybq6 final)by exact(Ybq7 mid final rec ret R Ps Finish).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)Ca).
assert(Kept:FLOOKUP(globals final)(strlit "scratch_ptr")=FLOOKUP(globals mid)(strlit "scratch_ptr")).
{ refine(globals_check_sound _ _(YuO _ 0)YaXW _ mid final _ Cm Finish);vm_compute;reflexivity. }
exists rec;split;[change(FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord rec));rewrite Cursor,Kept;exact Ps|].
exact(YjR2 mid final rec kind msg ret R K M Finish).
Qed.
Lemma YjR4 {F} fields(caller s:state 64 F)rec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) -> (forall off key,List.In(off,key)fields ->(n2w off:word 64)<>n2w 16/\exists w,Ya s key w) ->YcEd caller(fill_resume fields)s ->globals caller=globals s/\Yl caller rec 16=Yl s rec 16.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Keys P.
- pose proof(Yb4l Y3F Yapa caller s eq_refl P)as ->;auto.
- destruct(Yb4k Y3F Yapa caller s(Store(YfH(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u&Put&Tail).
destruct(Keys off key(or_introl eq_refl))as(Far&w&W).
destruct(YbQ s u _(Var Local key)_ w(YdJ _ _ _ _ Rec)W Put)as(_&_&Other).
destruct(Ybm _ _ _ _ Put)as(L&G).
destruct(IH u ltac:(rewrite G;exact Rec)ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Tag].
split;[exact(eq_trans Global G)|rewrite Tag;unfold Yl;apply Other].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;exact(Far(eq_sym Eq)).
Qed.
Lemma YjR5 {F} (caller s:state 64 F)rec:code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiW s(strlit "csnap"::YfT) ->YcEd caller Ynz s ->globals caller=globals s/\Yl caller rec 16=Yl s rec 16.
Proof.
intros C Rec Keys P.
pose proof(YcEf caller s _(YcEf caller s _ P))as Snap.
destruct(YcEg caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YKh)Snap)as(pc&ls&rt&v&mid& (vs&Args&Look&Clock) &Run&Sh&Path).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as<- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with YcEd _ _ ?st=>set(u:=st)in*end.
refine(YjR4 YKh caller u rec Rec _ Path).
intros off key In;cbn[YKh List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;(split;[intro Bad;apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad|]).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:= [declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges YhpH child_body Qhh.YY6/\ spine_check child_start_edges YhpH Y3F child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YjR6(p:prog 64):=match p with Dec k _ _(Seq _(Seq(If _(Raise _ _)_)_))=>bool_decide(k=strlit "csnap")|_=>false end.
Local Definition YjR7(f:funname):=bool_decide(f=strlit "start_child").
Local Example child_origins_checked:YAU YjR6 Ymt YjR7/\ excludes_site(Yip YjR6 Ymt)(fun _=>true)QG.entry_call=true/\ YjR6 QG.entry_call=false/\YjR6 child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjR8 {F}(start caller:state 64 F)rec:code start=Yi ->reached QG.entry_call start Qhh.YY6 caller ->FLOOKUP(globals caller)(strlit "cur_cont")=Some(ValWord rec) ->exists kind,Yl caller rec 16=panSem.Word kind/\(kind=n2w 1 \/kind=n2w 2).
Proof.
intros Code At Cur.
destruct child_start_route_checked as(Route&Stops).
destruct(YeW _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YJ _ _ Code _ _ Origin)as Ce.
destruct child_origins_checked as((D0&P0) &E0&Off0&Mk).
assert(Fields:exists cm kind,Ya en(strlit "cm")cm/\Ya en(strlit "kind")kind/\(kind=n2w 1 \/kind=n2w 2) /\YiW en YfT).
{ destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Origin Mk)as(p&s&AtP&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YJ _ _ Code _ _ AtP)as Cs.
destruct(YjR1 start s p args _ ls rt Code AtP Call Enter)as(kind&K&Two).
destruct(YdKR s args _ ls rt Cs Enter)as(_&a&b&c&d&x&f&g&h&_&Cm&Kb&_&_&Sc).
exists a,kind;exact(conj Cm(conj K(conj Two Sc))). }
destruct Fields as(cm&kind&Cm&Kind&Two&Scalars).
pose proof(YtA _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcEd caller(Dec(strlit "csnap")One(Const(n2w 0)) (Seq YgM YcRF))en)in Path.
pose proof(YTF Y3F Yapa caller en(strlit "csnap")One(Const(n2w 0)) (Seq YgM YcRF)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4k Y3F Yapa caller _ YgM YcRF eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4k Y3F Yapa caller checked YcRD _ eq_refl Rest)as(guarded&Guard&Tail).
assert(guarded=checked)by exact(YcRC _ _ _ _ _ Guard);subst guarded.
pose proof(YcEf caller checked _ Tail)as Before.
destruct(Yb4k Y3F Yapa caller checked YcRE Ynz eq_refl Before)as(setup&Open&After).
assert(Cc:code checked=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Prefix);exact Ce).
assert(Keep:forall key,List.In key(strlit "cm"::strlit "kind"::YfT) ->FLOOKUP(locals checked)key=FLOOKUP(locals en)key).
{ intros key In;cbn[YfT List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals checked)?key]=>rewrite(Ybf key YgM eq_refl _ _ _ Prefix Logic.I)end;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(CmC:Ya checked(strlit "cm")cm)by(unfold Ya;rewrite Keep by(cbn;auto);exact Cm).
assert(KC:Ya checked(strlit "kind")kind)by(unfold Ya;rewrite Keep by(cbn;auto);exact Kind).
assert(Snap:exists w,Ya checked(strlit "csnap")w).
{ pose proof(YbFw(strlit "csnap")YgM eq_refl _ checked None Prefix Logic.I)as Shape.
unfold YKo in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals checked)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals checked)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
destruct(YbM _ _ checked setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
unfold Ya in CmC,KC;cbn[extra.OPT_MMAP eval]in Args;rewrite CmC,KC in Args;injection Args as<-.
pose proof(Yak _ _ _ _ _ _ _ _ _ Cc YaeG Lookup)as ->.
assert(Ls:ls=(FEMPTY|+ (strlit "msg",ValWord cm)) |+ (strlit "kind",ValWord kind)).
{ unfold lookup_code in Lookup;rewrite Cc,YaeG in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _;reflexivity. }
destruct(YjR3(set_locals ls(dec_clock checked))out kind cm value Cc ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite Ls,!FLOOKUP_UPDATE;reflexivity)Run)as(r&Rc&Tag).
set(z:=set_locals(locals checked)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc).
assert(Sz:YiW z(strlit "csnap"::YfT)).
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals checked)key=Some(ValWord w)).
rewrite Keep by(right;right;exact In);exact W. }
destruct(YjR5 caller z r Cz Rc Sz After)as(G&T).
rewrite G in Cur;change(FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Rc in Cur;injection Cur as<-.
exists kind;split;[rewrite T;exact Tag|exact Two].
Qed.
End Qcyc.
Module Qcyd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qacp QT QN QU Qam QdC QcR QZ Qhh Qab.
Import lemmas.
Import SourceSemantics.
Import QT QN QU Qam Qj4 QbL QZ QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qhh.
Import Base.
Import Parameters.
Import panSem.
Import QiP Qhh QT Qav QaW QcC QaH Qab Qaq QJ Qc9 Qcd QN QG.
Import Qjr QdC QcHJ Qcyc QaX Qi0 QuL QU Qam.
Import panLang.
Open Scope N_scope.
Local Abbreviation Yh3:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb6S(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb6V p||YhpH p.
Local Example startup_origins_checked:YAU startup_body_mark Ymt startup_name/\ YAU startup_call_mark startup_tail_mark Ymt/\ excludes_site(Yip startup_body_mark Ymt)(fun _=>true)QG.entry_call=true/\ excludes_site(Yip startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeM invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yh3=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:YhpH p=true ->p=Qhh.YY6.
Proof.
unfold YhpH;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb6W in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v") |_=>false end.
Local Definition invokes_prologue(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match Yh3 with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:YAU prologue_mark Ymt prologue_name/\ excludes_site(Yip prologue_mark Ymt)(fun _=>true)QG.entry_call=true/\ prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:YeM invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue Yh3 prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YjR9 {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start Yh3 entry ->exists caller,Yj entry=Yj caller/\clock entry+1<=clock caller/\ (reached QG.entry_call start Yce caller \/reached QG.entry_call start Qhh.YY6 caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb6W in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygi _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb6Z in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call YpM)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qhh.YY6 in InTail.
inversion InTail;subst;exact Path.
Qed.
Theorem YjRA {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start prologue en ->exists entry,reached QG.entry_call start Yh3 entry/\ Yj en=Yj entry/\clock en+1<=clock entry.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Ygi _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeW _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yj s=Yj entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia.
Qed.
  Theorem YjRB {F}(start en:state 64 F)ev rec:code start=Yi ->reached QG.entry_call start prologue en ->YqB en ev rec ->exists x,reached QG.entry_call start Yce x/\Yj en=Yj x/\clock en+2<=clock x.
Proof.
intros Code Visit Root.
destruct(YjRA start en Code Visit)as(entry&At&Same&Tick).
destruct(YjR9 start entry Code At)as(x&Same2&Tick2& [Launch|Child]).
- exists x;split;[exact Launch|split;[exact(eq_trans Same Same2)|lia]].
- exfalso.
assert(Rx:YqB x ev rec)by(change(YqB(Yj x)ev rec);rewrite<-Same2,<-Same;exact Root).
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
Local Definition guarded_transfer:=match YvB with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:YvB=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Theorem YjRD {F}(s t:state 64 F)ev msg r:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 112=panSem.Word msg ->evaluate(prologue,s)=(r,t) ->Yb6c r ->~YiQ s msg ->clock t+1<=clock s.
Proof.
intros Ev Ptr E Exit Busy.
assert(Ne:r<>Some Error)by(intros ->;exact Exit).
assert(Nt:r<>Some TimeOut)by(intros ->;exact Exit).
destruct(YazN s t ev msg r Ev Ptr E Ne)as(DP&DT).
destruct(Yl s msg 136)as[flag]eqn:Flag.
assert(Nz:flag<>n2w 0)by(intros ->;apply Busy;exists(n2w 0);auto).
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
pose proof(YYO s ev msg Ev DP Ptr)as Read;unfold Ybb,YfH in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq YvB Yk8,YD9 s msg)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
set(st:=YD9 s msg)in*.
destruct(evaluate(Seq YvB Yk8,st))as[o u]eqn:Main;injection E as -> <-.
change(clock u+1<=clock s);change(clock s)with(clock st).
pose proof(YMY st _ _ flag(Ybg st(strlit "msg")msg(n2w 136)eq_refl)DT Flag)as Rf.
assert(G:eval st transfer_guard=Some(ValWord(n2w 1))).
{ change(match eval st(panLang.Load One(increment(strlit "msg")(n2w 136)))with|Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 1:word 64))).
rewrite Rf;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite evaluate_eqn in Main;cbn[evaluate_body]in Main;rewrite fix_clock_evaluate in Main.
destruct(evaluate(YvB,st))as[o1 u1]eqn:Pre.
assert(First:o1<>Some Error ->o1<>Some TimeOut ->clock u1+1<=clock st).
{ intros Ne1 Nt1;rewrite prologue_prefix_shape,evaluate_eqn in Pre;cbn[evaluate_body]in Pre;rewrite G in Pre.
change(evaluate(guarded_transfer,st)=(o1,u1))in Pre.
unfold guarded_transfer in Pre;cbn[YvB prologue Yh guestFn_frame_prologue body]in Pre.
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
  Theorem YjRE {F}(start en fin:state 64 F)r ev rec msg:code start=Yi ->reached QG.entry_call start prologue en ->YqB en ev rec ->Yl en ev 112=panSem.Word msg ->evaluate(prologue,en)=(r,fin) ->Yb6c r ->~YiQ en msg ->exists x,reached QG.entry_call start Yce x/\Yj en=Yj x/\clock fin+3<=clock x.
Proof.
intros Code Visit Root Ptr Run Exit Busy.
destruct(YjRB start en ev rec Code Visit Root)as(x&Launch&Same&Tick).
pose proof(YjRD en fin ev msg r(proj1 Root)Ptr Run Exit Busy).
exists x;split;[exact Launch|split;[exact Same|lia]].
Qed.
End Qcyd.
Module Qcye.
  Import Qb3M Qck2 Qck4 QL9 QRs Q37 Qcgu QbC QaQ.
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
Import QfJ Qb2 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qd6 QJ Qab QyO QcB Qat QaT Qae Qa0 Qco.
Import alignment.
Import QcjR Qab.
Import lemmas.
Import QEP QWk QL9 QRs Qng QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QcF Qaa Qao QQ QaH QfG QyC Qac QJ Qaj Qj5 Qfv QaQ QN Qae Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Import QcdQ Qat Qa0.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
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
Import QZ Qaa QaE Qng QN Qat Qau QaT Qae Qa0 Qco QL9 Qbs QaQ QyO QWO QbC QRs Q37.
Import HostMemory.
Import Qcat QQ QU QaP QcjV Qa8 QRs Q37 QWk Q3B QcjW Qck4 Qck5 Qcjh QckK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition message_offsets:=[16;24;32;152;160].
  Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {Yji:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yl s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=Yp6 s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg: (forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->16<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yn s hp -> (forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns -> (forall a,YC fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yl;apply K;unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YP<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjh.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key -> (forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i) ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QWk.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(Q3B.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitc s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(QcjW.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yca(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(Qck4.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(YihT s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YP ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeG tx log s ->(untouched_message msg)s tx fence ->YeG tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(Yits s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YXq s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YOP s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yp6 en tx fence).
{ destruct St as(St&_);refine(YitZ s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YCn fin t tx log End Jf))|].
change((untouched_message msg) (Yj t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YikD e site bs tx msg owns ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->(untouched_message msg)e tx fence ->YeG tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yl site msg i=Yl e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yl;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(QckK.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
  Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yn s hp ->off<=168 ->~List.In off message_offsets -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yl t msg i=Yl s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(YmJ s h hp Ptr H)as Eq;subst h.
unfold Yl;apply K;[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End Qcye.
Module Qcyf.
  Import lemmas.
Import QEP QWk QL9 QRs QaE Qcye.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qrj QcF Qaa Qao QaG QaU QQ QaH Qdg QfG QyC Qac Qaq QJ QaV QbD Qj5 Qfv QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCt Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeG tx log s/\(untouched_message msg)s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia) (fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya1,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YEv f=true ->YN site f args ->reached Ya1 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yej Ya1 en depth_journal Ya1).
{ refine(YhhK en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbD Ya1 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Words.
End Qcyf.
Module Qcyg.
  Import QaE QVh QcjR QWk Qng Qcye Qcyf QQm QbKe Qb3e QbAb QbU Qkf Qbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QV9 QaU Qbc Qaj QcZ Qdu QbD QWM Qca Qao QaI QaN Qam QZ QU Qck Qag QJ Qaq Qac QQ QbA QG QN QT Qdz Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qr7 QaQ Qj5 QfQ QhA QEC Q2l Qb3c QcF QdK Qb0j QlD Qae QxD Qb3d Qbc QbRC QT QF5 Qv5 QbA QaG QQ Qac QJ Qaj Qdu QN Qlp Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yp3 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp3 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QEP Qcas Qcam QPL Qyc QaV.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaM,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaM en YAg gate ->P gate ->YfoA gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YyJ f=true ->f<>strlit "memcpy" ->YN site f args ->reached YaM en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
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
rewrite Yo in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yen6 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YvX s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaM en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yej root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeo2 q)(fun q f=>outside_copy f&&mark q f)root=true ->Yej root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yeni root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdD no_reads YhH q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YLX _ _ _ _ _ Run Good)as ->.
destruct(YbRg _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRf en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3c.Y2X _ _ _ _ Run)as[v V].
destruct(YMd YYb Ypf dispatch_writer_exclusion YaM FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yo in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YLX _ _ _ _ _ Run Good)as ->.
destruct(YbRm _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ys6 s t _ _(ev+n2w i)%w scratchStart Ms(YdJ s _ ev i SiteEv)ltac:(rewrite Yo by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3c.Y2X _ _ _ _ Run)as[v V].
destruct(YMd Y5x Ypf dispatch_frame_nested YaM FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(YdJ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yo in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcN x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yeiz x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymf h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRv f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YhE body(set_locals ls(dec_clock x))a(proj1 Mx) (YbRu x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YhE body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YTx x _ _ _ _ _ ev _(proj1 Mx)Cur(YZ4 ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbD YaM en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yej YaM en P YAg).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yeng s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymf _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yo by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yaj owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y8S s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymf _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfo8 mid ev msg).
{ exact(YfoB s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yld mid site x ->YOq site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yld(fun _=>false)YOq(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yd3 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yej YaM en P YaM).
{ refine(Check owns en YaM copy_leaf Y3u Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Words.
End Qcyg.
Module Qcyh.
  Import QcjR QWk QaE Qcye Qcyf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qa5s QaAL QaEp QlW QJ QQ Qdu Qj5 QfQ Qr7 Qae Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEP Qcas Qcam QkG QhA Qaq Qao QZ Qbs.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgG en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaM en site x ->YN site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(Ybqr _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVR x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y3l call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHA call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YvX call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Words.
End Qcyh.
Module Qcyi.
  Import alignment.
Import QWR QcjW QcjR QRs QbKZ Qcw QhV Qcye Qcyf QVh QVH.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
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
Import QG QT QN QU QQ QJ QqP Qcg QhV QaH Qfv Qj5 QcF Qkf Qak QdK QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEP QGy Qcas Qa8 Qao QSX QCx Qcat Qb4D Qa0 Qbl.
Import extra.
Import Qdp QaT Qau QbKZ Qhx QCx Qcw Qa0 Qbl QbKa Qcau.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLS side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitc s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YD bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YBs x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=Qhx.Ytp \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YBs x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaJ dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Words.
End Qcyi.
Module Qcyj.
  Import QcjR QWk Qcyf QcjX Qcye Qcyi QbKe QEC Qck QaG Qv5 QP7 QPL QVh QhA QI5 QacN QbKd QVH Qaq.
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
Import Qas Qau Qfw QaC QaT Qa8 QQ QN QT QJ QaP QaE Qit QdB QcB Qac Qab QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX QwE Qyc Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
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
Import QPL QG QT QN QQ QJ QqP Qaq QaH Qfv Qj5 QcF QaC QbU Qas Qac QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT.
Import QEP QGy Qcas Qa8 Qao QSX Qaq.
Import extra.
Import QaT Qau Qhx Qag Qcau.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->YyJ(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->reached YaM en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(YfoV q _ args W Outer Here eq_refl). }
unfold YOq in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(YfoT q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(YfoS q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfo6 mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzF s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfo9 mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YsX key top addresses Al Size)].
Qed.
End Storage.
End Words.
End Qcyj.
Module Qcyk.
  Import QcjR QWk Qng QaE Qcye Qcyf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qv5 Qaj Qab Qaq Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j Qb47 QEP QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->YyJ f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YyJ in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeoy x z f args body ls rt r P lower Yuc account_leaf 5 M _ _ _ Non(Yep0 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y28 in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Yenl a A)as[tab ->].
destruct(YSH tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3w(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3v sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT5 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Words.
End Qcyk.
Module Qcyl.
  Import Qcb3 QcjR QcjS QcjT QcjY QcjZ QcjX Qcja Qcjb Qcye Qcyf Qcyg Qcyh Qcyi Qcyj Qcyk QVH QWR Qhx Qcax Qcay QaC Qas QSX QXN QfG QcF QVh Qaq QEP Qfr Qg8 QJ QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QbU QaG Qg8 QaH Qdg QfG QyC QJ Qab Qaj QO1 QcB Qfr Qj5 Qfv QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya1 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached Ya1 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
End Tail.
End Words.
End Qcyl.
Module Qcym.
  Import QcjQ QWk QcjR Qcjc QaE Qcye Qcyf Qcyl Qcjd Qcjf QUN QOE QbIi Q2v QxB Qce QlD Qbn Qc2 Qab Qj5 QSN Qmm QbKc Qcb3 QDi QVH QI5 QWR Qhx Qcax Qcay Qas QSX QXN QfG QcF QVh Qak QEP QJ Qlh QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qmm QU QaG QQ QaH Qdg QfG QyC Qac Qbm Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->YsN after msg bs ->YPr after msg stop ->Ydu after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfo3 depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof(YbD Ya1 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y9z=Some(ValWord msg)).
{ apply(Ye4 call frame 112 msg Active(Ycn call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YsN call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdN raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(YitT call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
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
End Qcym.
Module Qcyn.
  Import QL9 QRs QWk Qcjh QaE Qng Qay Qcye Qcjr Q7O QcDb Qcf QbD QfZ QcZ Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qfr Qg8 Qad Qae Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3q Qbc Qaj Qab QSR Qaq QaV Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j QEP QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjq QHr QTe.
Section Words.
Context {Yji:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya55:forallb(phrase_tree_check Yuc account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YD bs) /\w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeG tx log u/\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Ye8(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)b.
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
split;[|exact(YCy s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,Yuc q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaZ o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y28 in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Yenl a A)as[tab ->].
destruct(YSH tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3w(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3v sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI t msg).
{ exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YGx sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvt sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YT5 input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT5 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yej body call Live body).
{ refine(Y1Z body call Live(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdD no_reads YhH a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbD body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeoY body call Live lower Yuc account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Words.
End Qcyn.
Module Qcyo.
  Import Qcjs Q3B Qa2 Qng QRs Qay Qcye Qcyn Qcjr Qcjn Qau Qah QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaU Qan Q7H QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbN2 QbJG QVs QaQ QHr QTe Qj5 Qa8.
Section Words.
Context {Yji:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Yk9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->YiY entry written second ->loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yitm input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YQX _ _ _ _ Re)(Yac _ _ _ D)).
pose proof(Yvh entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yq(auth_row written a0))with written in L;lia. }
destruct(YfjQ entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1y o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfuf entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbN _ _(YbK _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Words.
End Qcyo.
Module Qcyp.
  Import Qcjz QcjW QL9 QRs Qb3 QcjR Qcat Qcye Qcyf Qcjr Q7O Qcjn Qcjo Qcjx.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf Qb3 QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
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
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEP QGy Qcas Qa8 QSX QCx Qcat Qb4D Qa0 Qbl Qcjq QTe Qj5 Q5A Qao Qcw Qd6 Qcau QfQ Qb3 Qfr Qg8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Import QbKZ Qdp Qhx QCx Qcjy.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(Ylm field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Yc7 call tx) ->YeG tx log call ->(untouched_message msg)call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yca 20 Kx key end) ->(live z/\Yc7 z tx) /\YeG tx log z/\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YBs x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YLS side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaJ) /\Yca(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeG tx log z/\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(YiT call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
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
exact(Apply(Some true)YaJ Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YD bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnw start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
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
End Qcyp.
Module Qcyq.
  Import Qcjs Q3B QWk Qck1 Qay Qcjh Qcye Qcyn QU Qb2 Qcjo Q7O Qcjn Qau QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qoq Qav Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A Qat QWO Qa8.
Import Qck6 QJi Qbj7 Qd6 Qcw Qoq Qag Qav QlD Q3d QG Qab.
Import lemmas.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynv root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Yca 32 larger hp/\(Yc7 s tx ->Yc7 en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YmJ _ hq hp Hq H)as ->.
destruct(Yitq s t hp clen _ _ _ ret Ms H Cap Clen(YfrF start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymf hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(Ygpn s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YD bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YC].
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Words.
End Qcyq.
Module Qcyr.
  Import Qcjs Q3B QWk Qay Qcjh Qcye Qcyn QU Qb2 Qcjo Q7O Qcjn Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qkf Qbs Qcye Qcyq.
Section Words.
Context {Yji:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Yc7 x tx in(forall en x y v dst desc,reached root s Yjj en ->reached Yjj en(Yh guestFn_jset)x ->Yca 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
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
split;[|change(Yc7(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(Yitu en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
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
exact(Yd3 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Words.
End Qcyr.
Module Qcys.
  Import QaT Qcjs Q3B QWk QhV Qcjh Qck5 Qa0 Qcyn.
Import QbJd SiteTracker QaU QbU.
Import Qck9 QckD QbEm QxB QcDR QpN QdK QaV Qdv QaC Qas QJ Qcye Qcyr QU Qcjo Q7O Qcjn QvW Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qbs Qcye Qcyq.
Section Words.
Context {Yji:MessageWords}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcA call ->reached YcA call Yi7 hs ->Ya hs(strlit "authority")key ->Yca 20 owns key ->lreach Yi7 hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbX bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcA call(Yh guestFn_jset)x ->YbF x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Yc7 x tx ->(live R y/\Yc7 y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Yaa _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVM call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhi9 hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcN u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbD _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply YkX)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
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
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex Yjj en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Words.
End Qcys.
Module Qcyt.
  Import Qcjs Qck5 Qcjh QHR QIq Qcye Qcyn Q7O QckF QckG QNX Q0i Q5S QE7 Q1F QckC Qdv QbLe QckB QcDL Qit Qcjn Qcjo.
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
Import Qas Qau Qfw Qae QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB QbC QcB QFk Q0i Qac Qab Qb4E QIq QHR Qww Qd6 QbU.
Import panLang.
Import Q5S QE7 Q1F Qaj Qbs.
Import QNX Qkf QwE Qyc Qdv QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qai QG.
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
Import QG QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf Qfr Qg8 QaC Qae QfQ QbU Qas QZ Qac QcB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae Qww QbC.
Import QEP QGy Qcas Q0i Qa8 QSX Qcat Qb4D Qcjq QTe Qj5 Q5A Qao Qd6 Qcau QfQ Qfr Qg8.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbF en log ->mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbX bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Yc7 en tx ->Yc7 t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Yc7 en tx ->Yc7 x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(Yitx start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YEr s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YWU s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y15 en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YRA u v value Mu(Yemk u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(YnC en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbF u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(Yity start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzs en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(YyN en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Ywz dst key val value Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yepm en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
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
End Qcyt.
Module Qcyu.
  Import Qcjs QWk Qcjh Qcye Qcyn Qcjr Q7O QcDb QWO Qbs QckI Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QJ QQ Qdu Qj5 Qr7 Qfr Qg8 Qad Qaa QU Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb0j.
Import QcX Qhx.
Import QEP Qcas Qcam Qao Qaa QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjq QHr QTe.
Section Words.
Context {Yji:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YCy ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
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
refine(Yiu0 s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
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
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI y msg).
{ exact(YHA sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YmJ sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YGx sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvt sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End Qcyu.
Module Qcyv.
  Import QckK Qcjs Qa2 Qng Qag Qcye Qcyn Qcjr Q7O QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU QcF.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QlD Qaa Qae Qad.
Import QpN SiteTracker QTe.
Import QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo.
Import Qcjl QcdQ QcDa QrE Qyk Qag QhU Qcf Qkf.
Section Words.
Context {Yji:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach YgP head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Yc7 entry tx ->cache_below entry written -> (live t/\Yc7 t tx) /\cache_below t written/\ (loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(YhiI head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(YhiG head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcO9 _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YpY _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yvh entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbN journal_key _(YbK journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikF entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End Qcyv.
Module Qcyw.
  Import Qcjs Qcju QcjW Qcjh QhV QaT Qcye Qcyn Qcyo Qcjr Q7O Qcjn Qcjo QbU QU Qaq QckO QbJH Qd6 QaQ Qau Qah QQ QcF Qao QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaU Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEP Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A QZ Qa8.
Import Q7C QckP QVG QbMx QaD QP1 QqD Qcjx QaC Qas QCx Qdp Qhx.
Section Words.
Context {Yji:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmK x ->QJ.entry_call x(strlit "recover_authority")[Yts]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child in(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Yc7 x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YkL owns key)written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Yc7 t tx/\Yca 20(YkL owns key)key/\ (loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YmK(strlit "recover_authority")[Yts])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YmK child[Yts]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(Ydv u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfuX call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaE _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YSH warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YBs call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(YkL owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YkL owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YCy fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YmK[Yts]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qcyw.
Module Qcyx.
  Import Q3B QWk QL9 QRs QaE Qng Qhp Qcye Qcjr Q7O QcDf QcDd Qcjn Qcjo QQW Q5A Qa2 Qah Qfv Qaj.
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
Import Qay QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaT Qa8 QY QQ QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qac Qab QIq QHR Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX QhU QwE Qyc Qcv Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L Qah Qd3 Qai QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QQ QJ Qaf Qac Qae Qas Qyq.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qan Qhp QhG QY Qbn Qyq.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEP QGy Qcak QbIc QaEv QfG Qdg Qao QcHH Qd3 Qcjt QbMw Qaa Qj5 Q5A QZ QWO Qlt Qa8 Qyq.
Import Qcjq Q6e QPL QHr QTe Qcjs Qcye Qcyn.
Section Words.
Context {Yji:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaZ r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in live entry/\Yc7 entry tx ->(live t/\Yc7 t tx) /\ (owns(YD bs)64 ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeG tx log entry ->(untouched_message msg)entry tx fence ->YeG tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y42 entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yvh entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybd start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y69 input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yh2 after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbN key _(YbK key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkG entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YGj _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5v depth entry _(YJ _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(YdyZ input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(YhiK entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(YhiM entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvt entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y5e child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yo in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YV4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(YhpF t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qcyx.
Module Qcyy.
  Import QRs QWk Qcjh Qay.
Import Q3B Qcye Qcjr Q7O QcEH QcE4 Qcjn QvW Qcjo Qag Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP Qb2 Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf QwE Qyc Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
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
Import QG QT QN QQ QJ QY QqP Qa7 Qby Qaq QhV QaH Qfv Qj5 QcF Qkf Qf7 Qec Qak QdK QaC Qae QfQ QbU Qas Qaa Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qao QSX Q0j QCx Qaq Qbn QcX Qcay Qcjq Qcjs QcD8 QHr QTe QWO Q5A QxB Qcye Qcyn.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex u/\Yc7 u tx).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmJ s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YD bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YD bs))by(apply YlI;lia).
assert(Hi:w2n(YD bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(Yhj4 s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YD bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhhe s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(YhjP s t bs tx msg fence first owns(YD bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Yvt s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yvh s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YD bs)) ->reached YcA origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YD bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)addresses Ex body call.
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
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydx YcA=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkX.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qcyy.
Module Qcyz.
  Import Q3B QWk QL9 QRs QaE Qcye Qcjr Q7O QcDb QckT Qcjn Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfQ QfG Qbs Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH Qfv ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qhx QaG QSN QPL Qak Qv5 Q5A QWM Qao QxB QlD.
Import QF5 QbA.
Import Qcjq QEP Qcam Qcas QbRC Qbc Qlp.
Import HostMemory.
Section Words.
Context {Yji:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yp3 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp3 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yp3 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Yc7 call tx ->(live t/\Yc7 t tx) /\ (w2n log+YP<=w2n tx ->YeG tx log call ->(untouched_message msg)call tx fence ->YeG tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yi6 pl bo a \/YiR frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(Yiu7 x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeo5 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YhE body call a(proj1 M)(YTx x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YGx call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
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
- refine(YvX call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YZ4 frame Fr).
Qed.
End Words.
End Qcyz.
Module Qcz0.
  Import Qcjs QWk Qcjh Qng Qcye Qcyn Qcjr Q7O QcDb QWO Qcjp QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV Qbn QaU QcF Qbj.
Local Opaque evaluate Yi guestAst.
Import QxB QUN.
Import SourceSemantics Parameters.
Import QHr QbJD QbJB Qfr Qg8 QlD Qaa Qad Qbj.
Import QpN SiteTracker QTe.
Import QbKv QEP Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjo QbJd QcDM QcCw Qey Qkf.
Section Words.
Context {Yji:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yi7=[] /\ allcalls(strlit "validate_authorization_checks")Yi7=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg) /\ YiY s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start YgP head ->lreach YgP head Yi7 m ->evaluate(Yi7,m)=(r,last) ->YaZ r ->lower<=clock last -> (forall q f xs u b ls rt o t,YKw f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YCy s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Yf2 _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,YbpF q=true ->lreach Yi7 m q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(YfjM start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(YfjH s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yaa _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yvh s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ymf _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Yvt s mid written second hp _ Pair H Top(Ymf _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YmJ s h0 hp H0 H)as Eq0;subst h0.
refine(YGx s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(Ymf _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YvX s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yo by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yi7 m YVX mid)by(exact(Yqa _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEz YVX mid Joint(fun _=>false)Yiti Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqa _ _ _ _ _ _ At V)as Caller.
pose proof(Yaa _ _ _ _ Caller)as VC.
pose proof(YbD _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yitj f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Yhi3 m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qcz0.
Module Qcz1.
  Import QaE Qcjg Qcju Qcjh QcjR Qcyf Qcym Qcyo QhV Qck0 Qcyp Qcjk Qcjr QckE Q7O Qcys QckH Qdv Qcyt QdK QckJ QcDR Qcyu Qcjn Qcjl QckL Qaw Qcyv QcDW Qcjo QckM Qcf Qkf QcCw Q7C QckQ Qcyw Qcjz Qag Qa7 QcvL QCx Qcyx.
Import Qcjs QckS Qby QHS QaC Qas Qcye Qcyn Qcyy Qyq Qgu QckO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC Qaq QcF Qck QO1 QQA Qaw Qr7 Qfr Qg8 QcB QaQ QbKQ Qj5 QaC QbU Qas QfG Qbs Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv QU Qai Qbj ProtectedGlobal Qag.
Import Qyq QDi QI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QWM QbU Qao.
Import QHr QF5.
Import QbLV Qau SiteTracker QTe QbKu.
Import QckU Qcjq QckV Qcye Qcyz Qcjd QcvM QQW QUN QOE QbIi QxB Qce QlD Qbn Qab.
Import Qd3 Qan QaQ Qai Qj5 QSN.
Import Q5A Q2V Qbj.
Import QDi QVH QI5 QHS QWR Qhx Qd6.
Import Q4A QCx.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG Qaw Qaa QcF QVh Qv5 Qck Qag Qaq QEP Qr7 Qfr Qg8 QJ QT6 QGy QwE QQR Qdv Qyq.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw QbU Qbj QaG Qg8 QQ QaH Qdg QfG QyC Qac Qai QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 Qfv QY QaQ QN QG Qae Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao QckW QbJH Qd6 Qfr.
Import QckX QckZ Qcka QcDQ Qey SiteTracker QHr QUN QpN.
Import Qcye Qcz0.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzF after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyG head second upper 20 24 ->Data frame head ->YTG call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,YiR frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->Yif start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->YsN after msg bs ->YPr after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbF x log) ->Yc7 after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbj.reached_byte_order _ _ _ _ Global),(Qbj.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yzi after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(Yfoo call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfot written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfgd head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y5e frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YD bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Yc7 x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)x/\Yc7 x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YkL owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach YgP head YmK sc ->QJ.entry_call sc(strlit "recover_authority")[Yts]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YmK sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Yca 20(YkL owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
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
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YCy x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitf after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfgd head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yd3 y bs tx msg fence first(YkL owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YkL owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcA call b entry ->mapped entry -> (forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key Ydx YcA=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yca 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(Ylm ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=YkL owns selected in YKw f=true ->List.In f loop_readers ->lreach YgP head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(Yiu4 f)key/\Yca 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Ylm field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yca 20 R key).
{ intros field x Vis Ne.
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(Yiu5 entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach YgP head YmK sc ->P sc ->lreach YmK sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yca 20(YkL owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lq))as Mu.
destruct(YiuC sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YR7 Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuF head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuB head sc y o lower P(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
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
destruct(Validate sc Y7t check[Yts;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YkL owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqa _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(Yp3 f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuA head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiD f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcA call p x ->Ya x(strlit "addr")key ->Yca 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Yc7 x tx ->(live y0/\Yc7 y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(Yiu2 _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhi9 m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qcf.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbD _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcN u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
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
{ unfold Ya;rewrite(Yjq _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yac _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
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
End Qcz1.
Module Qcz2.
  Import QcjR Q3B QcjZ Q2U QvW QhV Qcye Qcyf Qcyk Qyq Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP QaE Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L QG Qyq.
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
Import QG QT QN QQ QJ QY QqP Qaq QhV QaH Qfv Qj5 QcF Qkf Qec Qak QdK QaC Qae QfQ QbU Qas Qac Qay QcB QaU Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEP QGy Qcas Qa8 Qao QHS QSX Q0j QCx Qaq Qbn QcX Qyq.
Section Words.
Context {Yji:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkX.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qcz2.
Module Qcz3.
  Import QcjR Q3B Qng QcjZ Q2U QvW Qhp QhV Qcye Qcyf Qcyk Qyq Qfv Qaj.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qab QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX Qkf QhU QwE Qyc Qcv Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import QclL QcGr Qj5 Q7L Qd3 Qai QG Qyq.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QJ Qaf Qae Qas QaC QbU Qyq.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qhp QhG QY Qbn Qyq.
Import panProps.
Import Qkf.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Qb4D Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEP QGy Qcak Qb9l Qb3m QhA QbIc QaEv QfG Qdg Qao QcHH Qb4D Qaa Qd3.
Section Words.
Context {Yji:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth YaM en ->reached YaM en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaZ r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YJ _ _ C _ _ Hit)as Code.
destruct(Y42 s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybd(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkX).
pose proof(Y69 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkG s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YD bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YeoD input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd3 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YV4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YQh t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YGj _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5v depth s _(YJ _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yo by lia;reflexivity).
split.
-- exact(eq_trans(Yf47 input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yo by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End Qcz3.
Module Qcz4.
  Import Q2V QcjR QcjS QcjT QcjY QcjZ QcjX QcvQ QcvR QaE Qcye Qcyf Qcyg Qcyh Qcyi Qcyj Qcyk Qcz2 Qcz3.
Import QP7 QVH QHS QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QfG QkG QcF QVh Qu2 QB9 Qck Qak Qag Qaq QEP Qfr Qg8 Qrj QJ Qca QhA QT6 QGy QwE QQR Qyq.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QbU QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ Qab Qaj QO1 QcB Qfr Qj5 Qfv QY QN QG Qbs Qyq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao QcvO QaH.
Import Qcye Qcyl.
Section Words.
Context {Yji:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya1 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya1 depth YaM en ->YgG en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Qcyl.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YEv f=true ->YN site f args ->reached Ya1 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(YsQ after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycn depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yd9 frame)by(apply Ylw;rewrite<-(proj2 M);apply(Ycn depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yai _ _(proj1 active_writer_table)Ya1 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YEv in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd2C depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yl in*;rewrite Mem;exact NZ)ltac:(unfold Yl in*;rewrite Mem;exact Env)ltac:(unfold Yl in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaM,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbD Ya1 depth site x _ args YaM ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbD Ya1 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbD YaM call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last Qhx.Ytp fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qhx.Ytp Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YfoR u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End Qcz4.
Module Qcz5.
  Import Qcjd Qcjf QxB QlD Qab Qhj QaQ Qai Qj5 QSN Qcb3 Qbj QVH QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QX6 Qao Qhj QaQ Qai Qj5 QSN.
Import Q2V Qbj.
Import QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE QQR.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao QVH QWR Qhx.
Import Q4A.
Import Q2U QaC Qas Qay.
Import QSX QXN QA0 QfG QkG Qaw QbS Qaa QcF QVh QEP Qr7 Qfr Qg8 QJ Qca QhA QT6 QvW QGy QwE QQR.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qaw QbU Qbj QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qr7 Qfr Qj5 QbS Qfv QY QaQ QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qao QcvN QcvM Q2V QSJ QckV Qdg Qcye Qcz1.
Open Scope N_scope.
Import QSJ QcvO QcvS QcvN Qcjg QcjR Qcjh Q2V QcvM Qaz Qap QRs Q37 QL9 Qcye Qcyf Qcym Qcz1 Qcz4.
Section Words.
Context {Yji:MessageWords}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->YeG tx log s/\(untouched_message msg)s tx fence.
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
assert(Cover:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YD bs)(Ydl(YD bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(YkX _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,YeG tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->YeG tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaB YE preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YCC p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(YsQ p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya1 depth YaM en ->YgG en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycm _ _ _ U P)as(Up&Pp).
refine(Yu1 start p depth en cut child _ M(Qaw.Yac _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(YsQ p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI depth msg)by exact(Yzi p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End Qcz5.
Module Qcz6.
Import QceP QceM Qcd5 Qcjg Qby Qcjc Qiz QcjR Qcjh QJ Qaj Qfv Qcji Qbqi Qcgu QfJ QSq Q37 QRs QL9 Qkf Qcjj Qcd0 QaH Qco QwE Qas Qcjk Qckb QckV Qay QDi QI5 Qcjf QEP Qt8 QSa QQN QT6 QGy Qdv QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ Qfv QfG Qa5 QaH QavW Qj5 Qkq QaQ Qkx QaC QbU Qas Qhj Qae QZ Qac Qbs QfQ Qad Qai Qah QT QN QU QaT Qau Qmm QcB.
Open Scope N_scope.
Import HostMemory.
Import QbKQ QRa Qyc QcjN Qag Qoq Qav.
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
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ Qnh Qbv Qxb QSa QS2 QRp Qac Qai QJ QYB QGB Qhj Qj5 Qdl Qa5 QN QG Qay Qae Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QX8 Qkf Qag QaQ.
Import alignment.
Import HostMemory.
Import QzM QTS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU Qbv Qxb Qb3W Qkf QaC QaQ Qdl QbU Qas Qt8 Qkx QfQ QaP Qbs Qae QJ Qay QZ Qiz QaH Qhj Qby Qah Qa5 QQ Qac Qad Qkq Qat Qb2.
Open Scope N_scope.
Import QchW Qyc Qcaj Qcb2 Qxj QQN.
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
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ Qnh Qbv Qxb QSa QS2 QRp Qac Qai QJ QYB QGB Qhj Qj5 Qdl Qa5 QN QG Qay Qae Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QX8 Qkf Qag QaQ.
Import alignment.
Import HostMemory.
Import QzM QTS.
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
Import Qxj Qb2 QZ Qag QU QbU Qkx QTX QaX QaM QQ Qgq Qpl Qbv QxA QJ Qab Qdl QaQ QN Qae Qbs Qba Qad Qul QDX QZ3 Qb3R.
Open Scope N_scope.
Import QaC Qac9 Qbu QBa Qmm Qbs Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnS Qaj Qbv QY QaM QQ QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QbL Qao QCQ QfG QY Qah Qai QaH Qf0 Qfv Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qnh QxA QaX QZ QLQ Qa2 Qac QavW.
Local Opaque evaluate Yi.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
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
Import QU QhS Qf0 QbL QaM Qaj Qa5 QdV QaJ.
Local Opaque Yi guestAst evaluate.
Import QaC QaH Qai.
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
Import Qnh Qfv QfG Qmm.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5N QhS.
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
Import QU QhS.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QhS QaH.
Import QbL.
Import Qgq.
Import Qmm.
Import QCQ Qbu Q6d.
Import Q5N Qbs QaC Qay QN QT QJ Qag Qbv QU QG Qaj QQ QY Qbx QaX Qa5 Qae Qad Qac Qah QaT QZ QaJ Qb8 Qab Qau QLQ QdV Qnh Q7k Qfv QfG Qa2 Qas Qf0 Qpl QxA Qul Qb0 Q9Y.
Import ffi.
Import Qbv.
Import QY Qbx QaX Qae Qad Qah QaT QZ.
Import Qb8 Qab Qay Qau.
Import QLe QNp.
Import Qag QQ Qac Qas.
Import Qav QaH QhS Qf0 QbL QaM Qaj Qa5 QdV QN QT QJ QU QG Qb0z QcCk QaJ.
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
Import QU Qf0.
Import Parameters.
Import QaX Qa5.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbL QdV Qfv.
Import extra.
Import option.
Import list.
Import Qgq.
Import Qai QZ Qnh QfG Qmm.
Import QCQ Qbu Q6d.
Import QdV Q5N QY.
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
Import Qj5 QaC Qdl Qt8 Qbv QqP QG QJ QQ QY Qah QaJ Qai QU Qad Qab QZ Qiz Qas Qac Qa5 Qay QN QT Qhj Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdV Qgq QaX QRp Qj5 QJ.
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
Import Qb8 QT Qai QJ QY QN QG Qk7.
Import words.
Import Qk7 Qbs QaC QaH Qay Qai.
Import QN QT QJ QaM Qag Qc7 Qbv QU ProtectedGlobal Qby Qav.
Import QG Qaj QQ QY Qbx QaX Qa5 Qae Qad Qac Qah QaT QZ Qhf QaJ QbY Qb8 Qab Qau Qfw Qa8 Qat QbL QLQ QdV Qnh Q7k Qfv QfG Qmm QwB Qbj Qa2 Qao.
Import Qem.
Import option.
Import QbZ QaP Qdl QbU QavS QZ3 Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qf0 Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qbu Qba QvO Q6d Qac9.
Import QxA QTP Qul Qb0 Q9Y Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe QaC Qas QZ QQw QLQ Qbx Qav Qbj Qat Qau Qoq Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbL QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QU QaX.
Import Qay QdV QaJ QNp Qb0x QaC QZ Qmm Qbj QQ QaH QfG Qnh Qac QJ Qab Qaj Qdl Qfv QY QN Qae Qbs.
Import Base.
Import Qas QZ Qmm Qbj QaM QfG Qnh Qfv Qau Qay Qba Qad QU Qbs QhS QcYL QcYM QaC QT Qah QQ QaH Qac Qai QJ Qab Qdl QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import Qdl QY7 QcoS QNp QdB Qb2 Qln Qk7.
Import QceX QceY Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBB QBv QqU Qnq QaC Q8M Qas Qdv Qou Q0Q Qlr Qha QiW QcO QjB QcB Qfv Qco Q0B Qok QbU QcfT Qccn Qcck Qccl Qccm QnO Qccp QcfU QlH.
Import QcWd Q7m QfY QcWu Qat Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q74 Qms QoI QnY QhQ Qig QcZC Qsg QnI QYg QcY0 Q8f.
Import Qw5 QwY QhS.
Import QmG.
Import Qay Qby.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import QAU Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qa5 Qba Qbj Qb0 QG6 Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import Qac QmJ QuK Qi2 QbY Qe4 QSV QvO Qzk QaR QfR Qa3 Qf0.
Import Qaj.
Import Qgb.
Import ProtectedGlobal Qa2.
Import QaM Qah QkC QBW Qtb Qag QzD QaJ Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qav QIS QJk QG Qb8 QaH QT QU Qao QN QQ QZ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ QY Qai Qem Qbu QRI.
Import Qad Qae QaQ Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QdV Qbx QaX QaJ Qgv.
Import QG5.
Import Q4M.
Import Qzk Qf0 QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK Quz.
Import QzT QbOU Qbgb QbsI QbsX.
Import Q20 QD7 QRo QbRR Qba Qgx QsT Qbq Qjw Qpy Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc Q59 QUh QW5.
Import Qxw.
Import Qbv Qai Qoz QTO Qhl Qhx Qj7 QBa QnS Qah Qfv Qnh Qul QTP Qgb QbL Qrl Qg7 Qa8 Qat Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e Qbis Qb2 QbRf QP8 Qa3 QcWi QzF QbsY QbsL QcWj Qbgd QcQc QbM Qui Qb0 QcQT Q8s Qay Qco Qiv QaT Qko Qdu QpN QRU Qzt Qng Qas Qb5d Q9P Qbu Q9F Qb5e Qb5f QaM QsL QCJ.
Import Qdl ProtectedGlobal.
Import Qa2 RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QZ QfG QaH QJ Qa4 QaR Qab QU QaC.
Import Qao FrameIterationWork Qaj.
Import QY Qex Q8i Qag Qcu QjJ QcB Qkq QaQ Qbs Qae Qad Q2I QQ2 QcF Qac Qbj.
Import QQ2.
Import QTK QkC.
Import Qdl.
Import RunInvCont.
Import Qc7 QKY Qhx QaJ QnS Qgv QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QDX QKy Qpl QLG Qfw Qay QKF QEU QdB QDH QLw QaM Qa5 Qhf QbY Qb8 Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT Qf0 Qgq QxA Qul QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD Qb0 Qbv QL7 Qby QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QaC QbU QaQ QDN Qat.
Import Qit QSM QaT QjN QRz Qng QRU QcF Qdu Qbs.
Import Qa2 QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8 Qav.
Import Qeg.
Import Q7S Qbj Qae QbRZ Qac QdV Qbx Qah Qag QU.
Import QPa QPO Qoz Qtb QbL QBG Qaj.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ Qba QCF Qcu QAx Qbu QbLV QcZG Qbz Qui Qao Qad Qub.
Import QZ Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import Qo1 Q20 QBb Qai QY QN QgU QG QkT.
Import Qag QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw QpO QgU QaJ Qay QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 QY Qkj QZ Qab Qac Qgk Qfs Ql8 Qae Qgx Qa3 Qpe Qbq QaR QjW Qah QQ Qai Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import Qb8 QZ QgV QsT QaM QoW QgU Qpy Qae QmJ QcI2 Qba QSN QkT Qa5 Qiz.
Import Q6g Q7v QUT Qcnu Qcnv Qsp Qcnx Qcny.
Import QaC Qas Qb0 QU Qdv FrameIterationWork Qa4 QaR QQ QaH Qai Qaj QqQ QhQ QoF Qrb QjB QcB QaQ QN QG Qay Qco.
Import Qqn QpH QoQ QpV Qha Qbz Qa3 QBE Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QbU QfY QcTn Qp1 Qcu QJ Qse QoM QlH QoJ.
Import BBCopy QaJ.
Import QY Qab QoV Qq3 Qou Qad Qah Qhn Qbq Qac QT QnY QoI Qo1 Qrz Qjw Qig QrU QrS Qr4 QqR QqI QqF QqG.
Import panSem.
Import QAF QAo QfY QcB Qk7 Q8f QXt QaH Qb8.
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
Import Qc3d QSO Qb8 QbY QT Qag QU QHL Qp9 Qt9 Qah QaJ QcHv QQ Qac Qai QJ QoW Qab QXx QY QN QG Qay Qby QcHy QcI2 Qk7 Q7v Q2P QK4 Qc3c QkT QZ Qiz Qa5 Q6g QUT QDz.
Import panSem.
Import QcpU QcpV.
Import panSem.
Import panSem.
Import Qfy QZK QCN QMw QWU Qeg QZL Qyo Qaj QZh QVa QaM Qc7 Qbv ProtectedGlobal Qbx QaX Qa5 Qhf Qb8 Qfw Qbb Qms QBR Qln Qb2 Qh5 Qba QmM Qhl Qgv Qj7 Qh7.
Import Qay.
Import Qby Qah.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QbY Qac QaJ QdB Qab Qhj QaP QT Qag QU QQ QJ QN QEL Qau Qat Qit QZ Qas QG QY Qae Qai QaT Qav Qad Qoq QDz Qt8 QPS QXt QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QnI QqU QJE Qnq QaH QAo QfQ QK4 Qcpb QXe QPX Qcq4 Qtu.
Import panSem.
Import QrT Q9k.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q6Q Q9z Qic QSO QwO QoW QbY.
Local Opaque evaluate.
Import QSY Q6g QkT QzM QwO Qiz.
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
Import Qah QcI3 QQ Qai QJ Qa5 QN QG QaT QkT Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbs QaC QaH Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 Qbv QU ProtectedGlobal Qby Qav.
Import Parameters.
Import QG Qaj QQ QY Qbx QaX Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qhf QaJ QbY Qb8 Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QbL QLQ QdV Qnh Q7k Qfv QfG Qmm QwB Qbj Qa2 Qao.
Import Qem.
Import extra.
Import option.
Import QbZ QaP Qdl QbU QavS QZ3 Qas Qt8 Qazj Qazk.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF Q5N.
Import QhS Qf0 Qa3 Qa6 Qgq Qbb Qpl Qhl.
Import QfR Qgn QnS Qgb QBa QCQ Qbu Qba QvO Q6d Qac9.
Import QxA QTP Qul Qb0 Q9Y Qgv.
Import ffi.
Import QvB QkC.
Import Qhz QtJ Qoa.
Import Qh5 Qeg QmM.
Import Qj7 Qh7.
Import QaJ QNp QLe.
Import words alignment.
Import SourceSemantics Parameters.
Import QaC Qas QZ QQw QLQ Qbx Qav Qbj Qat Qau Qoq Qay Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbL QdV.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qay.
Import QbL QdV Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QaJ QNp Qb0x.
Local Opaque Yi guestAst.
Import Qb2 Qms Qdl QDX QZ3 Qxj Qcb2 Qco Qyq Q2V QcvA QcoR QSq QcI3 QkT QGB.
Open Scope N_scope.
Import QSJ QnO Qb0 Q6d.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7O QcwY QcwZ.
  Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynv Yco=true.
Proof. vm_compute;reflexivity. Qed.
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 Ypo YhK=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)YfN=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)YfN)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjRF input ctxt s0 k cut sc els w lw o ls rt child(t:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YjMk start sc cut ->Y2M sc ->Yaw sc ->YHo sc ->reached QG.entry_call start YcQ sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->let e:=set_locals els(dec_clock sc)in let en:=set_locals lw(dec_clock w)in follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Ya w(strlit "msg")msg ->reached(YrQ(strlit "process_message"))w Yco en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Yco en YaA p ->cut+1+1<=clock p -> (forall m,Ya sc(strlit "m")m ->YbG sc m) ->exists bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,Yn sc packet/\ ordinary_open_state start(cut+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child/\ (YbG p msg/\Ybh p child msg) /\ (exists b,reached QG.entry_call start YaO b/\cut+1<=clock b/\Ya b(strlit "pl")pl) /\ FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals p)(strlit "bal_accounts")=Some(ValWord dir) /\later_words sc p.
Proof.
intros D start U P Facts Reserve SiteLinks FeeSite Rsc Enter e en Route Mw WP Men Ro MO Mo Ent Run p EP Time Ordered0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybe e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(reached_trans _ _ _ _ _ _ At(YdH _ _ _ _ _ Route))as Rw.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Ren.
pose proof(Yay _ _ _ _ EP)as Tpe.
pose proof(Yay _ _ _ _ WP)as Tw.
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Route))as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YIM start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLq start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(Yfo start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yay _ _ _ _ Path0).
pose proof(Yay _ _ _ _ ToEn).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ ToLoop));lia. }
destruct(Yn4 input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YAa input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YD bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YD bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(YhqL sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:YhqJ sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2E input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqf base key).
assert(Full:YaW sc bs tx msg0 fence first owns0)by exact(Yiqe sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(Yepz e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYQ _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(Yiav start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeG tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YCn sc e tx log eq_refl OwnJ)). }
  pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
change(follows_route(Ypo++[seq_first;conditional_no])YhK e(YrQ(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Steps1&Steps2).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YR1 e mid r msg0 ptr Ce NamedE Region Cell Steps1)as(Er&Mmid&CellMid&_);subst r.
pose proof(Yecw _ _ _ Steps2)as Ew;subst w.
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
pose proof(YjMl mid mid msg ptr Mmid CellMid Steps2)as NZ.
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YMQ e mid YdR packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBi key0(Reflected key0 In)e mid YdR packet fp sp Ce Arena Ordered Steps1). }
pose proof(YdH _ _ _ _ _ Steps1)as VisitMid.
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbJ _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YBi key0(Yihe key0 H)e mid YdR packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(Y9q e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihF start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yrt;cbn;tauto)))as(Placed&ColdCache).
assert(EnFrame:Yj en=Yj mid)by reflexivity.
pose proof(allocation_heap_frame e mid en packet stop Heap EnFrame)as HeapEn.
pose proof(Ygz mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)as InitEn.
pose proof(creation_cache_frame mid en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)as ColdEn.
pose proof(process_exit_frame start mid en bs arr tx msg fence first packet EnFrame Placed)as PlacedEn.
assert(KeysEn:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key0=FLOOKUP(globals e)key0)by exact Keys.
  assert(MsgLow:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Bound;lia).
assert(Tt:cut<=clock t)by(change(cut+1+1<=clock t)in Time;lia).
destruct(Y17 input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt)as(Captured&Lay).
destruct(YTc input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y58 ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbN key0 _(YbK key0 10)YfN Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
pose proof(table_heap_after _ _ _ _ HeapEn)as HpStop.
assert(HF:table_heap_frame en p stop stop).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbJ _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Bound;lia. }
set(owns:=Yaj owns0 packet stop)in*.
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:Y7 p bs tx msg fence first owns/\ Ym6 p bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)).
{ refine(Yhr en p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stop stop Mn InitEn PacketOwned Room HF _ _);apply OpenKeys;cbn;tauto. }
pose proof(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mn)open_process_keeps_cache_pointer EP))as WsAfter.
destruct(packet_cache_open start en p stop stop bs pl rows n bo arr tx log buf msg fence first packet HF WsAfter ColdEn PlacedEn)as(ColdP&Current).
assert(Handles:Ydu p child msg).
{ pose proof(YfnJ en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd71 input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs). }
assert(Linked:Ybh p child msg).
{ pose proof(YfnJ en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDP input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs)as((tb&_&H168&H152) &L176&_&_).
split;[|exact L176].
change(theWord(Yl t child 168)=theWord(Yl t msg 152));now rewrite H168,H152. }
assert(Origin:wrapper_packet_origin start(cut+1)YaA p msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP)))))))). }
assert(NamesP:forall q z,reached YaA p q z ->YbF z log).
{ intros q z R.
exact(YmC Ybe e _ z log Ce ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP(reached_trans _ _ _ _ _ _ EP R)))(proj1 Journal)). }
assert(FieldsP:transfer_fields p msg tx fence child owns).
{ refine(YihX e en p bs pl rows n bo arr tx log buf msg fence first packet stop stop child key ptr owns(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cold Storage0 SendCell(proj1 Reg) (or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)PtrLow PtrEnd _ HeapEn(proj1 InitEn)HF Link).
intros b0 len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names2:forall k0,List.In k0[strlit "bal_accounts";Yag false] ->FLOOKUP(globals p)k0=FLOOKUP(globals en)k0).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame sc en packet stop)by(destruct HeapEn;constructor;assumption).
destruct(Yfne sc en p bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop stop owns Seed Warm SiteFrame HF(fun name I=>KeysEn name(or_intror(or_intror I)))Names2(proj1 After) (or_intror(conj eq_refl eq_refl)))as(Scan0&_).
assert(KeyLog:w2n(YD bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YD bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YD bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
assert(Recipient:YsN sc msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Target(proj1 Dest NZ))))).
pose proof(Yenm sc en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(Yenm en p msg bs stop stop InEn HF ltac:(lia))as InP.
pose proof(Yfnf sc msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfng sc en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfng en p msg stop stop EntryHead HF)as HeadP.
assert(StorageP:Yp6 p tx fence).
{ refine(YitX e en p bs tx fence packet stop stop Cold Storage0 _ HeapEn HF).
pose proof Full as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ SiteFrame))as E0;injection E0 as ->;lia. }
assert(FeeP:YeG tx log p).
{ destruct Owned as(world&item&_&_&_&_&G).
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals sc)(strlit "journal_n"))by exact(GKeep _(or_introl eq_refl)).
pose proof(Yitd sc en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count(conj(Ycc e sc eq_refl(proj1 FeeStart))(YCn e sc tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yitd en p bs tx log msg fence first stop stop owns(proj1 InitEn)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y58;cbn;tauto. }
assert(RowsP:Yc7 p tx)by exact(Yite e en p bs tx msg fence first packet stop stop owns0 Full Cold HeapEn HF).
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
+exact(GKeep(strlit "ws")ltac:(unfold Yrt;cbn;tauto)).
+exact(KeysEn(strlit "bal_accounts")ltac:(cbn;tauto)).
+exact(KeysEn(Yag false)ltac:(cbn;tauto)). }
2:{ split.
- refine(Yr2 en p msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Yr2 sc en msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Ordered0 msg Named))).
+intros a I;apply(table_older_words _ _ _ _ HF);unfold YC in I;lia.
+intros a I;apply(table_older_words _ _ _ _ SiteFrame);unfold YC in I;lia.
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
End Qcz6.
Module Qcz7.
Import QVH QWR Qhx Q4A Q2U QaC Qas Qay QSX QXN QfG Qaa QcF QVh QEP QJ QT6 QGy QwE QQR Qdv Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qah QQ QaH QfG QyC Qai QJ Qab Qaj QO1 QcB Qj5 Qfv QY QaQ QN QG Qbs Qco QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QX6 Qat Qao.
Import alignment.
Import QcvO Q2V QQR QaN QwE Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qaf Qcvv QcvP QhD.
Import Qcvy Qcvz QjB QcPg QfY QJ5 QRs Qa3 QlH.
Import Qau QYg QcwZ Qcwa Qcx7 Qcx8 QcvA QSJ Qcvw Qgq QaX Qa5 QY7 Qnq Qic QkT Qbx QaJ QRq.
Import ffi.
Import List.
Import QcI3 Qco Qas QaX Qgq Qab Qcd Qa5 QcIH QcIJ Qat Qau QcIS Qdu QWM Qao QaN QZ Qaf QQ QG QN QT Qah QY QaJ Qai QbM QaH QfG QxB QJ Qaa Qacu Qaj Qfv QhD QcIp.
Import Parameters SourceSemantics.
Import QN QG QkT QQ Qah Qai QSJ QY7 Qic QT1 QGy Qdv QeP QaNa QcyW QcyU QcxY QcvO QcwZ QcxZ QcxU QcxS QcIp QcIS QcI3.
Import Qm2 QT1 QeP QaC QlS Qay QaN QWO Qco Qdv Qaj QhD Qcd QcvA QSJ Qcz6 QRq QaNa Qbx Qah.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma prepared_address_rows(s:S)bs pl rows n bo arr tx log buf msg fence first src dst(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Yaw s ->w2n(YD bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yl s msg 16=panSem.Word src ->Yl s msg 32=panSem.Word dst -> (YcG bs src \/YhQ s bs tx msg fence first src) -> (YcG bs dst \/YhQ s bs tx msg fence first dst) ->YhrW s msg.
Proof.
intros R Sub Links KeyTx J From To Src Dst.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(YvC s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yey s bs tx msg fence first _ owns R Sub)Links KeyTx)as Ix.
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),fence,first,src,dst.
exact(conj(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows)))(conj J(conj From(conj To(conj Src Dst))))).
Qed.
  Lemma launch_journal(s z x:S)log:YbF x log ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(J&_)Store Same;destruct(Ybm _ _ _ _ Store)as(_&G).
rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact J.
Qed.
  Theorem YjRG input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock x ->QY7.Y9O start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YhrW s msg.
Proof.
intros D start U P Systems Txs Res TimeX Launch s Prep Ts.
destruct(created_launch_links input ctxt s0 k lower x p msg D U P Systems Txs Res TimeX Launch)as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&Rsc&TimeP&ToP&Entry&Inc&Open&_&Msgs&_&_&Words&Mc).
pose proof(Y9N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct Launch as(s1&z&o&ls&rt&ch&t&w&lw&Rp&Prep1&_&Store&Same&_&_&_&_&_&_&_&_&_&_&_&PX&_).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
destruct Orders as(O1&O2&O3&O4&O5&O6&O7&O8&O9&_).
destruct(YjNp input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s child D U P O1 O2 O3 O4 O5 O6 O7 O8 O9 Rp Open Prep ltac:(lia))as(((R&_) &_& ((Links&_) &_) &_) &_&Cells&_).
destruct R as(R&_).
destruct Entry as(_&_&_&_& (_&_&_&ArrTx&_) &_&_&_&Room&_&_&_&_&_&_&_&_&_&_&_&_&KeyArr&_).
pose proof Open as(_&Names&_&_& (_&_& (src&FromCell&SrcQ) &dst&ToCell&DstQ) & (_&_&_&Place) &_).
pose proof(launch_journal s z x log(Names Yce x PX)Store Same)as Jn.
pose proof(Yay _ _ _ _ ToP)as Tsc.
pose proof(Yhr1 input ctxt s0 k lower D U P Res)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(At16:YC msg 176(msg+n2w 16)%w)by(unfold YC;rewrite Yo by lia;lia).
assert(FromSc:Yl sc msg 16=panSem.Word src).
{ unfold Yl in FromCell|-*;rewrite<-(Words _ At16),<-(Msgs _ At16);exact FromCell. }
pose proof(proj1(Sender sc Rsc ltac:(lia))msg src Mc FromSc)as SrcAl.
destruct(Place dst ToCell)as(DstAl&_).
assert(KeyTx:w2n(YD bs)+59<=w2n tx).
{ lia. }
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src dst wide R _ Links KeyTx _ _ _ _ _).
- intros b len O;apply O4;left;exact O.
- exact Jn.
- rewrite(Cells 16 ltac:(lia));exact FromCell.
- rewrite(Cells 32 ltac:(lia));exact ToCell.
- right;exact(Yhrv s bs tx msg fence first src wide SrcAl SrcQ R).
- right;exact(Yhrv s bs tx msg fence first dst wide DstAl DstQ R).
Qed.
  Theorem YjRH input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->lower+1+1<=clock x ->QY7.YapU start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YhrW s msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch s Prep Ts.
destruct Launch as(s1&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep1&_&Store&Same&_&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YjQq sc els _ m(YJ _ _(proj1 M)_ _ Rc)Mc Enter)as Me.
assert(CE:reached YcQ sc YhK e).
{ assert(Shape:exists key sh q,YcQ=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
assert(m=msg).
{ pose proof(YcSo _ _ _ _(strlit "msg")_ w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc CE))Route)as L.
pose proof(eq_trans(eq_sym(Mw:FLOOKUP(locals w)(strlit "msg")=_))(eq_trans L Me))as E;injection E as E;exact(eq_sym E). }
subst m.
assert(ToP:reached YcQ sc YaA p)by exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP))).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(Yay _ _ _ _ ToP)as Tsc.
pose proof(YLO input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YJ1 input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YC0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YQR input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjRF input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&HeapSc&OpenS&_&_&_&_&Later).
rewrite<-Ep in OpenS,Later.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp OpenS Prep ltac:(lia))as(((R&_) &_) &_&_).
destruct(@Qcz5.ordinary_preparation_journal(fun i c=>c=Yl p msg i)input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp OpenS(fun i _=>eq_refl)Prep ltac:(lia))as((LinksS&Owner) &_&Kept).
pose proof OpenS as((_&_&Sponge&PlBs&_&KeyArr&ArrBuf&BufTx&_&BsKey&_&Room&Stop&StopHi) &_&Names&_& ((Rq&_) &_) & (_&_& (src&FromCell&SrcQ) &_) &_& ((ptr&_&PtrBs&_&ToCell) &_) &_).
pose proof(launch_journal s z x log(Names Yce x PX)Store Same)as Jn.
pose proof Rq as(hq&_&_&_&_&_&_&BsTx&TxF&FMsg&_).
pose proof(Yhr1 input ctxt s0 k lower D U P Rest)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(FromSc:Yl sc msg 16=panSem.Word src).
{ destruct Later as((hp&top&Hp&_&_&_&Low) &_).
pose proof(YmJ _ _ _ Hp HeapSc)as E;subst hp.
unfold Yl in FromCell|-*;rewrite<-Low;[exact FromCell| |];rewrite Yo by lia;lia. }
pose proof(proj1(Sender sc Rc ltac:(lia))msg src Mc FromSc)as SrcAl.
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src ptr _ R _ LinksS ltac:(lia)_ _ _ _ _).
- intros b len O;left;left;left;exact O.
- exact Jn.
- rewrite(Kept 16 ltac:(cbn;auto));exact FromCell.
- rewrite(Kept 32 ltac:(cbn;auto));exact ToCell.
- right;exact(Yhrv s bs tx msg fence first src _ SrcAl SrcQ R).
- left;left;lia.
Qed.
End Qcz7.
Module Qcz8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qao Qnr QJ Qab QN QiS Qjf Qfa QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Qab Qfa Q1K QZT QcF QxB QF5 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa QkT QcyW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcya.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QcO QAm.
Local Opaque evaluate guestAst Yi.
Lemma YjRI start low high:low+1<=high ->Yhg start(low+1) ->Yhg start high.
Proof.
intros Le;replace high with(low+N.of_nat(N.to_nat(high-(low+1)))+1)by lia.
generalize(N.to_nat(high-(low+1)));clear high Le;intros m Base;induction m as[|m IH].
- replace(low+N.of_nat 0)with low by lia;exact Base.
- replace(low+N.of_nat(S m))with(low+N.of_nat m+1)by lia;exact(YjN1 start(low+N.of_nat m)IH).
Qed.
    End Qcz8.
Module Qcz9.
Import Qiu.
  Import QVH QWR Qhx Q4A Q2U Qas QSX QXN QfG Qaa QcF QVh QEP QJ QT6 QGy QwE QQR Qcd QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj QaG Qah QQ QaH QfG QyC Qai QhN QJ Qab Qaj QO1 QcB Qj5 Qfv QN QG Qbs Qba QRa QQN Qyc.
Import HostMemory.
Import QYr Q0A QdC QX6 Qao.
Import alignment.
Import QcvO Q2V QQR QaN Qam QaI QwE QL9 Q37 QWk Q3B Qxj QcvT QclO Qcli Q1l Qcvu Qclj Qaf Qcvv QcvP QhD Qfa.
Import Qcvy Qcvz QjB QcPg QfY QcTj QJ5 QRs Qa3 QlH.
Import Qau QYg QcwZ Qcwa Qcx7 QSJ Qcvw QaX QY7 QTz Qnq Qic QkT.
Import ffi.
Import List.
Import Qas QaX QdC Qab Qcd QuL QcIH QcIJ Qjr Qau QcIS QcIk Qba Qbj Qdu QWM Qao QaI QaN Qam QZ QU Qaf QQ QG QN QT QaG Qah Qai QbM QaH QfG Qfa QxB QJ Qaa Qacu Qaj Qf0 QCQ QcIj Qfv QhD.
Import Parameters SourceSemantics.
Import QkT QTz QcpT QcyD QSJ QY7 QcxU QcxS Qic QGy QhN QcIS QcyU QcyV QcyW QZ QT Qao Qam Qai QdC Qnr Qaf QJ Qab Qcd QuL QN QG Qi0 QiS Qjf Qfa QQ Qah Qjr QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbM Qai Qaf QJ QN QG QZ Qao QaG QdC Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Qab Qbj QuL Qi0 Q1K Q33 Qaa QZT QcF QxB QF5 QaG Qa6 QcyZ QcIS Qfa QkT QcyW Qcya Qcyd QuW QcO QAm Qic Qcz7 Qcz8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YjRJ(start s z x p en:state 64 HostMemory.HostMemory)ev rec msg:mapped start ->reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->evaluate(Yrg,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->YqB x ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YhrW s msg ->YhrW en msg.
Proof.
intros M Rp Prep Store Same(w0&V)Ren Eq Root Floor Gap Rows.
destruct(evaluate_invariants _ _ _ _ Prep)as(Ds&_&Bs&_).
destruct(Ybm _ _ _ _ Store)as(_&G).
assert(CurZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-G;exact(proj1(proj2 Root))).
destruct(YbQ z x _ _ _ _(YdJ z _ rec 24 CurZ) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
refine(Yhru s en msg _ _ _ _ Rows).
- change(globals(Yj en)=globals s);rewrite Eq;exact(eq_trans G(f_equal snd Same)).
- now rewrite Ds,(Qba.YbJ _ _ _ _ Ren),(Qba.YbJ _ _ _ _ Rp).
- now rewrite Bs,(Qbj.reached_byte_order _ _ _ _ Ren),(Qbj.reached_byte_order _ _ _ _ Rp).
- intros a Bound;change(memory(Yj en)a=memory s a);rewrite Eq;change(memory x a=memory s a).
rewrite Keep;[now rewrite(f_equal fst Same:memory z=memory s)|].
intro E;subst a.
rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YjRK input ctxt s0 k lower(x en:state 64 HostMemory.HostMemory)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YmE start(lower+1) ->Yfx start(lower+1) ->Yhg start(lower+1) ->setter_tables_from start(lower+1+1) ->Yh7 start(lower+1) ->lower+1+1<=clock x ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->YqB x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl en ev 112=Word msg ->~YiQ en msg ->YhrW en msg.
Proof.
intros D start U P Systems Txs Res Setters Au Tx Rx Ren Eq Root Fr Floor Gap Ptr Busy.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(AllReady:forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower+1<=clock sys ->system_entry_ready start sys).
{ intros sys Rs Ts.
destruct(Yj6Z input ctxt s0 k sys(lower+1)D U P Rs Ts)as(b&f&B&F&_&Ready& [E|Later]).
- subst f;exact Ready.
- exact(proj1(YjQV input ctxt s0 k lower D U P Systems Txs sys b f Rs Ts B F Later)). }
destruct(YjQo input ctxt s0 k(lower+1)x D U P Rx ltac:(lia)AllReady)as(p&m&Cases).
assert(Mem:forall a,memory en a=memory x a)by(intros a;change(memory(Yj en)a=memory(Yj x)a);now rewrite Eq).
assert(Name:forall s o ls rt child t,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrg,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->msg=m).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
assert(T:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Yhrt input ctxt s0 k o ls rt t child lower D U P Ro Ent Open T m Mo)as(_&_&Act&_).
assert(E:child=ev).
{ destruct Snap as(z&Store&Same&_);destruct(Ybm _ _ _ _ Store)as(_&G).
pose proof(YMO p s(YJ _ _(proj1 M)_ _ Rp)Prep(strlit "ev")(or_introl eq_refl))as K.
assert(Px:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child)).
{ rewrite G,(f_equal snd Same:globals z=globals s),K,Ep;exact Act. }
pose proof(eq_trans(eq_sym Px)(proj1 Root))as E;now injection E. }
subst child.
pose proof(YjQp input ctxt s0 k(lower+1)x p s o ev t m ls rt rec D U P Setters Au ltac:(lia)Rp Prep Ts Ro Mo Ep Ent Open Snap Fr Gap(proj1(proj2 Root)))as Cell.
unfold Yl in Ptr,Cell;rewrite Mem,Cell in Ptr;now injection Ptr. }
assert(OpenCase:forall s o ls rt child t,reached QG.entry_call start YaA p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) -> (exists z,evaluate(Yrg,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w) ->YhrW s m ->YhrW en msg).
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
  Definition YjRL(start:state 64 HostMemory.HostMemory)high:=YmE start high/\Yfx start high/\Yhg start high/\ Yh7 start high.
Lemma YjRM start low high:low+1<=high ->YjRL start(low+1) ->YjRL start high.
Proof.
intros Le(Systems&Txs&Res&Au).
refine(conj _(conj _(conj(YjRI start low high Le Res)_))).
- intros bo arr pl rows n bs cell sys fin rv Places Rs Run Time Req.
destruct(Systems bo arr pl rows n bs cell sys fin rv Places Rs Run ltac:(lia)Req)as(A&Rest);split;[|exact Rest].
intros s t child R Ac E T;exact(A s t child R Ac E ltac:(lia)).
- intros bo arr pl rows n bs cell en last v Places Re Run Time;exact(Txs bo arr pl rows n bs cell en last v Places Re Run ltac:(lia)).
- exact(Ym2 start(low+1)high Le Au).
Qed.
Theorem YjRN input ctxt s0 k cut(x en fin:state 64 HostMemory.HostMemory)r ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(clock(x)) ->cut+1<=clock x ->2<=clock x ->YjRL start(clock x-1) ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->YqB x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb6c r ->cut<=clock fin ->Yl en ev 112=Word msg ->~YiQ en msg ->YfuD en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low&E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YB QG.entry_call start(low+1))by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YA QG.entry_call start(low+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:YhrW en msg).
{ refine(YjRK input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YF en ev)by(change(YF(Yj en)ev);rewrite Frame;exact(proj1 Root)).
exact(YjQw input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr(YhrX input ctxt s0 k en msg D Visit Index)).
Qed.
Theorem YjRO input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->setter_tables_from start(cut+1+1) ->YjRL start(cut+1+1) ->Yii start cut.
Proof.
intros D start U P Setters Prior x en r fin ev rec msg Cut Origin Visit Frame Root Fr Floor Gap Run End Time Ptr Busy.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:YqB en ev rec)by(change(YqB(Yj en)ev rec);rewrite Frame;exact Root).
destruct(YjRE start en fin r ev rec msg C0 Visit Re Ptr Run End Busy)as(y&Launch&Same&Tick).
assert(Ry:YqB y ev rec)by(change(YqB(Yj y)ev rec);rewrite<-Same;exact Re).
exact(YjRN input ctxt s0 k cut y en fin r ev rec msg D U P(setter_tables_up _(cut+1+1) (clock y)ltac:(lia)Setters)ltac:(lia)ltac:(lia) (YjRM start(cut+1)(clock y-1)ltac:(lia)Prior)Launch Visit Same Ry Fr Floor Gap Run End Time Ptr Busy).
Qed.
End Qcz9.
Module QczA.
Import HostMemory.
Import QEl.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaJ Qai QcE Qcm Qji.
Open Scope N_scope.
  Lemma YjRP {F}(start:state 64 F)cut:clock start<cut ->YgY start cut.
Proof.
intros Past;split.
- intros head pre child At Prefix On Time.
pose proof(Yay _ _ _ _ At).
pose proof(Yay _ _ _ _(Ycl head pre Prefix));lia.
- split.
+intros head pre site fin child At Prefix On Time.
pose proof(Yay _ _ _ _ At).
pose proof(Yay _ _ _ _(Ycl head pre Prefix));lia.
+intros fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time.
pose proof(Yay _ _ _ _ Fin).
pose proof(Yay _ _ _ _ Stage).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock mid<=clock ready)in Le;lia.
Qed.
Lemma YjRQ(start:state 64 HostMemory.HostMemory)cut:clock start<cut ->YXs start cut.
Proof.
intros Past;split.
- intros head At Time;pose proof(Yay _ _ _ _ At);lia.
- split;[apply YjRP;lia|exact(proj2(proj2(YjRP start cut Past)))].
Qed.
  Theorem YjRR(start:state 64 HostMemory.HostMemory)(Work:N->Prop): (forall cut,clock start<cut ->Work cut) -> (forall cut,cut<=clock start ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) -> (forall high,cut<high ->Work high/\YXs start high) ->Work cut/\YXs start cut) ->forall cut,YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->Work cut/\YXs start cut.
Proof.
intros Past Step.
assert(Sweep:forall fuel:nat,forall cut,clock start<cut+N.of_nat fuel ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->Work cut/\YXs start cut).
{ induction fuel as[|fuel IH];intros cut Size U P.
- split;[apply Past|apply YjRQ];lia.
- destruct(N.lt_ge_cases(clock start)cut)as[End|Inside].
+exact(conj(Past cut End)(YjRQ start cut End)).
+apply(Step cut Inside U P);intros high Later.
destruct(YcDK QG.entry_call start(cut+1) (high+1)ltac:(lia)U P)as(Uh&Ph).
exact(IH high ltac:(lia)Uh Ph). }
intros cut;apply(Sweep(S(N.to_nat(clock start)))cut);lia.
Qed.
End QczA.
Module QML.
Import HostMemory.
Import QEl.
Import Lia.
Import Base Classical.
Import panLang.
Import panSem panProps pan_commonProps.
Import QG QaJ Qai QcE QczA QF3 QuW.
Open Scope N_scope.
  Definition YjRS(start:state 64 HostMemory.HostMemory)cut:=YB QG.entry_call start cut ->YA QG.entry_call start cut ->Yii start cut.
Theorem YjRT(start:state 64 HostMemory.HostMemory)(Work:N->Prop): (forall cut,clock start<cut ->Work cut) -> (forall cut,cut<=clock start ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) -> (forall high,cut<high ->Work high/\YXs start high) -> (forall high,cut<high ->YjRS start high) ->YjRS start cut/\Work cut/\YXs start cut) ->Yj6Q start/\ (forall cut,YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->Work cut/\YXs start cut).
Proof.
intros Past Step.
assert(Both:forall cut,YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) -> (YjRS start cut/\Work cut) /\YXs start cut).
{ apply(YjRR start(fun cut=>YjRS start cut/\Work cut)).
- intros cut End;split;[|exact(Past cut End)].
intros _ _ x en r fin ev rec msg Time At;pose proof(Yay _ _ _ _ At);lia.
- intros cut H U P IH.
destruct(Step cut H U P(fun high L=>conj(proj2(proj1(IH high L)))(proj2(IH high L))) (fun high L=>proj1(proj1(IH high L))))as(T&W&R).
exact(conj(conj T W)R). }
split.
- intros cut U P.
destruct(YcDK QG.entry_call start cut(cut+1)ltac:(lia)U P)as(U1&P1).
exact(proj1(proj1(Both cut U1 P1))U P).
- intros cut U P;destruct(Both cut U P)as((_&W) &R);exact(conj W R).
Qed.
End QML.
Module QczB.
Import QGN QcpQ QcpS QcT9.
Import QF3 QEl QxF QHH.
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
Import QG Qai QJ QN Qao Qa4 Qb1 QaR Qfa QkL Qb7 QbQh Quq Qs3 QfS QgV QgW QmJ Qg6 QdP Qb8 Qn7 Qei.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Definition YjRU:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Y4G input=18 ->YTk input=62 ->le64 input 474<=200000000 ->YyM input<=134217712 ->forall ctxt s0 k res t,decs_stcnames[]guestAst=Some ctxt ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->panSem.evaluate(QG.entry_call,set_clock k s0)=(res,t) ->YWi res out ->let start:=set_clock k s0 in let root:=QG.entry_call in Yj6R start/\Yj6Q start/\(Yj6I start ->YcMi start) /\ ((YiP7 start \/Yg4e start) /\forall lower,YB root start(lower+1) ->YA root start(lower+1) ->YwN start lower/\Yg9e start(lower+1)) /\ (Yj6K start ->YOf start ->Yg7 start ->QDT.Ye2W root start YWw) /\ (Yj6K start ->YOf start ->Yg7 start ->forall b,reached root start YaO b ->Yg2F start b/\YlF YaO b(Yjf start)YXl) /\ YjN5 start/\withdrawal_inputs start/\(forall lower,YB root start(lower+1) ->YA root start(lower+1) ->YXs start lower).
End QczB.
Module QczC.
Import QcpS QcT9.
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
Import QgV Qfa QJ QN QmJ.
Import BBCopy.
Import Qa4 QaR Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczC.
Module QczD.
Import QcpS QcT9.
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
Import QgV Qa4 QaR Qfa QJ QN QmJ Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczD.
Module QczE.
Import QcpS QcT9.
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
Import QgV Qfa QJ QN QmJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczE.
Module QczF.
Import QcpS QcT9.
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
Import QgV Qfa QJ QN QmJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
End QczF.
Module QczG.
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
Import QbY Qmz QaX QVe QUQ QaR QbP Qab.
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
Import Qbs QaH.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QG QbP Qak QQ Qg4 QaX QaT Qhf QbY Qab Qau Qfw Qa8 QbL QsR Qfv QfG Qao.
Import Qem.
Import option.
Import QbZ QaP QavS Qas Qt8 Qazj Qazk.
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
Import QNp QLe Qas QQw Qau Qbs QN QT QJ QG QQ QaX QaT Qab QbL QsR.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbL QaX.
Import QNp Qb0x QQ QaH QfG QJ Qab Qfv QN Qbs.
Import Base.
Import Qas QaM QfG Qfv Qau Qbs QhS QcYL QcYM QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QY7 QcoS QNp QdB Qln.
Import QceX QceY Qnt Qrr QoV Qq8 QoQ QOc QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL Q8M Qas Qou Q0Q Qlr Qha QiW QcO QcB Qfv Q0B Qok QcfT Qccn Qcck Qccl Qccm Qccp QcfU.
Import QcWd Q7m QfY QcWu Qcfc Qcfb Qcfk Qcfs Qcfz Qms QhQ Qig QcZC QcY0.
Import Qw5 QwY QhS.
Import QmG.
Import QbE5 QbB1 QbAy QbB0.
Import QiS SiteTracker.
Import Qdu Q9d QbQg QQa.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QbM.
Import QDC Qwi QPj.
Import Qkt.
Import Q5O.
Import QjT QgV.
Import Q1K QfG QZT QcF QF5 QxB Q8V.
Import Qex QdL Qqo.
Import QsL QE6 Qcu QP8 QzF.
Import Qoa Qau Qa8.
Import QLu QIL QCI.
Import Qbq.
Import QmJ QuK Qi2 QbY Qe4 QSV Qak QvO Qzk QaR QfR Qa3.
Import Qgb.
Import ProtectedGlobal.
Import QaM QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QbP QIS QJk QG QaH QT Qao QN QQ QuX QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import Qgk QV5.
Import Qaqm Qw5.
Import QkC Qh8 QaX Qgv.
Import QG5.
Import Q4M.
Import Qzk QvO.
Import QPr QnJ.
Import QDC Qwi Qgz Qub Q8v.
Import Qkt QPP QFg QTK.
Import QzT QbOU QbsI.
Import QD7 QRo QbRR Qbq Qha Qem Qbz.
Import BBCopy.
Import Qau Qfs.
Import BBPc QW5.
Import Qxw.
Import Qoz QTO Qhl Qhx Qj7 QBa Qfv QTP Qgb QbL Qrl Qg7 Qa8 Qeg.
Import QcZF QbsZ.
Import QbsK Qbgc Q9e QbRf QP8 Qa3 QcWi QzF QbsY QbsL Qbgd QbM Qui QaT Qko Qdu QpN QRU Qas Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import QG QT QN QQ QfG QaH QJ Qa4 QaR Qab Qak.
Import Qao FrameIterationWork.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import QQ2.
Import QTK QkC.
Import RunInvCont.
Import Qc7 QKY Qhx Qgv QbP QhS QIy QK9 QKL QsC QDU Qw5 QDy QHa.
Import QCC LowCells QJK.
Import QKy QLG Qfw QKF QEU QdB QDH QLw QaM Qg4 Qhf QbY Qa8 QLx QqP QKW QLv QMe QMV QNw QNx QM6 QNK QNV Qhz QLU Qgb QvB QBW QzD QBy QBX QCD QNF QNT QsR QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import QAT QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP Qj0.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import Qau QDN.
Import Qit QSM QaT QjN QRz QRU QcF Qdu Qbs.
Import QbZ QuX QFg.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qo7 Qbb QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw.
Import QPP SiteTracker QbQz ProtectedGlobal.
Import QaP QRo Qh8.
Import Qeg.
Import Q7S QbRZ.
Import QPa QPO Qoz Qtb QbL Qak QBG.
Import QsL Qkt QU5 QE6 QadW Qab Qex QaX QT Qo3 QaMd QzF QQ QCF Qcu QAx QbLV Qbz Qui Qao Qub.
Import Qgz FrameIterationWork Qa4 Qbq QaR QaH QJ Qa3.
Import QBb QN QG QkT.
Import QiS Qjf Qn3 QmG Qol QbM Qm3 Qjz Qnr Qnw Qak QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa4 Qkj Qab Qgk Qfs Ql8 Qa3 Qpe Qbq QaR QjW QQ Qhn.
Import BBPc BBJump BBSwap BBCopy Qem QjT.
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
Import QgV QaM QmJ QcI2 Qak QSN QkT Qiz.
Import Q6g Q7v QUT.
Import Qas FrameIterationWork Qa4 QaR QQ QaH QhQ QoF Qrb QcB QN QG.
Import Qqn QoQ Qha Qbz Qa3 Qr3 QcO Q0Q Qlr Qok QcSD Q0B Qnt QiW QfY QcTn Qp1 Qcu QJ.
Import BBCopy.
Import Qab QoV Qou Qhn Qbq QT Qrz Qig QrU QrS Qr4 QqR QqI QqF QqG.
Import panSem.
Import QAF QfY QcB QaH.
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
Import Qc3d QSO QbY QT QHL Qp9 Qt9 QcHv QQ QJ Qab QXx QN QG QcHy QcI2 Qak Q7v Q2P QK4 Qc3c QkT Qiz Q6g QUT QDz.
Import panSem.
Import QcpU QcpV.
Import panSem.
Import panSem.
Import Qfy QZK QCN QMw QWU Qeg QZL QZh QVa QaM Qc7 ProtectedGlobal QbP Qg4 QaX Qhf Qfw Qbb Qms QBR Qln Qh5 QmM Qhl Qgv Qj7 Qh7.
Import QLe.
Import QYL QZl.
Import QZB.
Import QOZ QZP QZ5 QbY Qak QdB Qab Qlu QaP QT QQ QJ QN QEL Qau Qit Qas QG QpM QaT QDz Qt8 QPS QZ2 QVi QQO QFr QWJ Q1S Q18 QzX Qa8 Qq7 QQG QchV QaH QfQ QK4 Qcpb QXe QPX Qcq4 Qtu.
Import panSem.
Import Q9k.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Q6Q.
Import Q9z Qic QSO QLq QbY.
Local Opaque evaluate.
Import QLq QSY QUJ.
Local Opaque evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma entry_head {F}(start en:state 64 F):mapped start ->reached QG.entry_call start Yaf en ->exists init j head ls rv last,reached QG.entry_call start(Seq Yet YfC)init/\earlier_transactions init head j/\ reached QG.entry_call start Ym9(set_locals ls(dec_clock(dec_clock head))) /\ evaluate(Ym9,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\ Yj en=Yj last/\clock en+1<=clock last/\clock last+2<=clock head.
Proof.
intros M Root.
destruct(Ycp7 start en M Root)as(u&Site&Called&_).
assert(Fen:Yj en=Yj u/\clock en+1<=clock u).
{ inversion Called;subst;split;[reflexivity|].
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs9&_&_&Tick)end.
pose proof(N.neq_0_lt_0(clock u));change(clock u-1+1<=clock u);lia. }
destruct Fen as(Fen&Tu).
destruct(Yef9 start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Cu).
destruct(YkT _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycoz start head M Loop)as(init&j&R&Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock last<=clock head-1-1)in Time.
exists init,j,head,ls,rv,last;split;[exact R|split;[exact Hist|split;[|split;[exact Run|split;[exact(eq_trans Fen Fu)|]]]]].
- eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter].
- assert(clock head>=2)by(destruct Enter as(vs8&_&_&Tk);cbn in Tk;lia);lia.
Qed.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
    End QczG.
Module QczH.
Import QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf Qfa QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Qfa Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import Qfa.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qfa QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  End QczH.
Module QczI.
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
Import QJ QN QhQ QcO.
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
Import QgV QaM QJ QN QmJ QSN Qiz QhQ QcO.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Import QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcpS QcO.
    End QczI.
Module QczJ.
Import QcSY Qr1 Qiu QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qai Qnr QJ Qab QN QG QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM Qai QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QG QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QG Qai QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qr1 Q2K Qai QN Q14 QG QkT.
Import ListNotations.
Import QcpS Qic QbS QcO QUJ Qcxc Qcy1 QaJ.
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
Import Qai QJ QN QG QaT QkT.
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
Import Qai QJ QbS QN QG QkT QhQ QcO QcSY.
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
Import Qr1 QgV QaM Qai QJ QN QG QmJ QSN QaJ QkT QbS Qiz QhQ QcO.
Import ListNotations.
Import QcSY Qr1 Qiu QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qai Qnr QJ Qab QN QG QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM Qai QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QG QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QG Qai QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qr1 Q2K Qai QN Q14 QG QkT.
Import ListNotations.
Import QcpS Qic QbS QcO QUJ Qcxc Qcy1 QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YjRV input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->Yhg start(cut+1+1) -> (cut<=clock start ->YmE start(cut+1+1) /\Yfx start(cut+1+1)) ->Yg3k start(cut+1) /\(cut<=clock start ->YiOA start(cut+1)).
Proof.
intros D start U P R Returns.
destruct(Ycm _ _ _ U P)as(Up&Pp).
destruct(N.le_gt_cases cut(clock start))as[Limit|Late].
- destruct(Returns Limit)as(Sys&Tx).
pose proof(YjNs input ctxt s0 k(cut+1)D U P Sys Tx R)as Cr.
split;[exact Cr|intro _Limit].
refine(YjQC input ctxt s0 k D cut Up Pp _ R Sys Tx Limit).
intros x m At Time Name;exact(Cr x m At ltac:(lia)Name).
- split;[|intro Bad;lia].
intros x m At Time;exfalso;pose proof(Yay _ _ _ _ At);lia.
Qed.
  Theorem YjRW input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YbR start(cut+1) ->Yhg start(cut+1+1) ->Yfx start(cut+1+1) ->Yhg start(cut+1) ->Yh7 start cut.
Proof.
intros D start U P Seeds Prior Txs Here.
destruct(YjRV input ctxt s0 k cut D U P Prior(fun _=>conj(YwI input ctxt s0 k(cut+1)D U P Seeds)Txs))as(Cr&Wr).
pose proof(Yhqy input ctxt s0 k cut D U P Here)as Pack.
exact(YiP6 input ctxt s0 k cut D U P(YhhT _ _(Yhk1 _ _ Pack))Cr Wr).
Qed.
End QczJ.
Module QczK.
Import Qiu QcT7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qai Qnr QJ Qab QN QG QiS Qjf QmG Qjz.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT QbM Qai QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qao QG QJ QN QT Qko QaP QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import Qau Qas.
Import ffi.
Import QG Qai QJ QT QN Qao QaH Qab Qa4 FrameIterationWork.
Import Qfv QaX Qas.
Import List.
Import HostMemory.
Import Parameters SourceSemantics.
Import Q2K Qai QN Q14 QG QkT.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcpS Qic QbS QcO.
Import QczJ.
  Theorem YjRX input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall cut,YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->Yhg start(cut+1)) -> (forall cut,YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->cut<=clock start ->YmE start(cut+1+1) /\Yfx start(cut+1+1)) ->Yj6R start.
Proof.
intros D start Steps Returns cut U P.
destruct(Ycm _ _ _ U P)as(Up&Pp).
destruct(YjRV input ctxt s0 k cut D U P(Steps(cut+1)Up Pp) (Returns cut U P))as(Cr&Wr).
pose proof(Yhqy input ctxt s0 k cut D U P(Steps cut U P))as Pack.
exact(YiP6 input ctxt s0 k cut D U P(YhhT _ _(Yhk1 _ _ Pack))Cr Wr).
Qed.
End QczK.
Module QczL.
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
Import QN Qqh QFa QZ Qaj Qao Qaa Qb9 Qbn QaI QJ QG QT QQ Qjy Qaq QbD Qly QBj QsY Qff Qac QeU Qbbs QyJ Qkj Qbc QAe QNz Qak QqB Qcl Qbu QfP QlW QgS QkX QiH Qq0 Qzn QhK.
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
assert(O:forall i,i<=96 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
- intros i I;transitivity(Yl x rec i);[|exact(W i I)].
assert(E:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
apply Keep;[lia| | |left;lia];intro Bad;apply(f_equal w2n)in Bad;rewrite O in Bad by lia;lia.
- transitivity(Yl x ev 88);[|exact H].
apply Keep;[rewrite O by lia;lia| | |right;reflexivity];intro Bad;apply(f_equal w2n)in Bad;rewrite !O in Bad by lia;lia.
Qed.
Lemma setup_store(x z o:S)ev rec a e r:Ywn[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRY o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->YjRY o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
refine(YjRZ x z o ev rec Fe Gap Ix(YfxF x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)_).
pose proof(proj1 Ix)as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
intros addr _ _ _ Aw;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro E0;subst addr.
assert(i=72 \/i=184)by(cbn in In;intuition lia).
destruct Aw as[Low|Same];[rewrite Off in Low by lia;lia|apply(f_equal w2n)in Same;rewrite !Off in Same by lia;lia].
Qed.
Theorem YjRa(start e y o:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(YjRY o ev rec)site f args) ->YjRY o ev rec e ->evaluate(Ydw(Yh f0),e)=(r,y) ->YaZ r ->YjRY o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRY o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Check:Yjp Yni(effect_function YsJ 5)(Ydw(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YBB _ e Q T _(Yp0 _ _ Q T YsJ _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Words&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
assert(Step:YcP f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YgXG _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(YiVP x ev rec 88 Fe Gap Sx eq_refl)as(K&_&_&_&_&Apart&_).
exact(proj2(proj2(YDD _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(YjRZ x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yo by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgX YgC _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
refine(YjRZ x z o ev rec Fe Gap Ix(YGO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YN]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End QczL.
Module QczM.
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
Import Qb0 QT QbW QaF Qao Qfo QbE Qah QcM6 Qpx QQ Qac Qai QJ Qab QcYg QcRb QY QaK QN QG QAR Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qqh QczL QFa Qbn Qgz QZ Qaa Qub Qly.
Lemma YjRb input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre r,evaluate(Ydw(Yh(Yax op)),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YfX op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Yi6r input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros pre r Run Flow.
assert(Inv:YjRY h ev rec pre).
{ refine(YjRa start h pre h _ ev rec r Kind(proj1 M)Root Mh Fr Gap _ _ Run Flow).
2:{ change(YjRY(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St&Obs) &BG) &_).
destruct(YiLS input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next&_) &Bz) &Keep).
refine(YjRZ x z h ev rec Fr Gap Full(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- intros q LowQ _ _ _;exact(Keep q LowQ). }
destruct Inv as(L&Words&Log);split;[exact L|];split.
- intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yl x rec i)Eq).
- intros _;rewrite Log;exact(f_equal(fun x=>Yl x ev 88)Eq).
Qed.
End QczM.
Module QczN.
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
Import QN Qqh QFa QZ Qaj Qao Qaa Qb9 Qbn QaI QJ QG QT QQ Qjy Qaq QbD Qly QBj QsY Qff Qac QeU Qbbs QyJ Qkj Qbc QAe QNz Qak QqB Qcl Qbu QfP QlW QgS QkX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbe5 Qbo.
Definition price_before(f0:decl 64):=before_mark Yr3(Ydw(Yh f0)).
Definition YjRc f:=YsJ f&&negb(bool_decide(f=strlit "extend_memory")).
Lemma YjRd f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yjp Yni(effect_function YjRc 5)(price_before f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition YjRe(o:S)ev rec(x:S):=rjbL o ev rec x/\Yl x ev 32=Yl o ev 32.
Lemma YjRf(o x z:S)ev rec:Yx z=Yx x ->YjRe o ev rec x ->YjRe o ev rec z.
Proof.
intros E(L&H);split;[exact(rjbL_data o x z ev rec E L)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact H.
Qed.
Lemma YjRg(x z o:S)ev rec a e r:Ywn[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRe o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->YjRe o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
split;[exact(YfxF x z o ev rec a e r Sq Fe Gap(proj1 Ix)Run Flow)|].
transitivity(Yl x ev 32);[|exact(proj2 Ix)].
pose proof(proj1 Ix)as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YjRh(start e y o:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,YdB Yia f=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(Ydw(Yh f0))e(YjRe o ev rec)site f args) ->YjRe o ev rec e ->evaluate(price_before f0,e)=(r,y) ->YaZ r ->YjRe o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRe o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(YjRf o x z ev rec E)).
pose proof(YjRd f0 Kind)as Check.
refine(YBB _ e Q T _(Yp0 _ _ Q T YjRc _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcP f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(K:YmS ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:YuS x ev(ev+n2w 32)%w).
{ pose proof Sx as((_&_&_&base&sp&cap&fp&top&Lb&_&Lc&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as<-;rewrite Lc in Hc;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YDD _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B&Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ transitivity(Yl x ev 32);[apply Mem;left;rewrite Yo by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' f args Wr Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YjRg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End QczN.
Module QczO.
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
Import QRk QLT QoC QT QQ Qao QZ Qbb Qax QeA Qa3 Qa6 QJ.
Open Scope N_scope.
Import Qbe5 QaM Qbe3.
Definition YjRi {F} p(s:state 64 F)q u:Prop:=forall target x,caller_path Yr3 target x q u ->caller_path Yr3 target x p s.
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
cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YyC s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(YgdF s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YI _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&Lift&R&Tail&Exit&Gu&Cells).
exists u,final;split;[intros target x P;exact(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Call target x(Lift target x P))|];split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End QczO.
Module QczP.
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
Import QN QQ Qao QaG QZ Qbe2 Qq6 QczO Qa53 QJ Qab QaM Qaj QaeO QrP Qax QeA Qft QaMh Qh0 Qae8 Qak1 QT Qac3 Qbdz Qbe1 Qbdx Qfo QCI QbeI Qa1 QkN Qac QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YjRl {F}(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(YgdC key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(Yjv i j k l) /\ YjRi(YgdC key tail)s(Y44 tail)u/\ reached(YgdC key tail)s(Y44 tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y44 tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Args L Body)as L1.
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgdC key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Yht);(strlit "n1",Yht);(strlit "s2",Yht);(strlit "n2",Yht)],(Y94,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,Yht)=shape_of ?v|- _=>destruct(YFP v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdFo entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddE entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
pose proof(YjRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tail Arg Look Call)as L2.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd6o st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygd8 u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCe[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(YgdB entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
assert(Lift:YjRi(YgdC key tail)s(Y44 tail)u)by(intros target x P;exact(L1 target x(L2 target x P))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(Ygd5 entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
Theorem YjRm {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(YgdC(Yhu op)tail)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(Yjv i j k l) /\ YjRi prog s(Y44 tail)at_payment/\ reached prog s(Y44 tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y44 tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCe[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(YjRk 8 prog prog s s t ev rv(Yge2 op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Scan&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(QkN.YTn _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(YgdC(Yhu op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(YjRl u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Next&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact Equote).
assert(Lift:YjRi prog s(Y44 tail)paid).
{ intros target x Path;apply(Scan target x).
eapply after_dec;[reflexivity|exact Read|reflexivity|exact(Next target x Path)]. }
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj Lift(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent)))))))))))))).
Qed.
End QczP.
Module QczQ.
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
Import QN Qbo Qbe5 QT Qfo QbeJ QQ Qao QaG QZ QJ QiH QU Qab Qq6 QaeO QrP QczP Qa5 QY QaM Qcx Qbe4 Qac Qag Qck Qbu QbeZ Qly Qjy Qbea Qax QFf Qa6 Qk5 Qbdj Qbeb QbE Qar BBCopy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YjRn {F} op(h:state 64 F)ev cur:=forall z,evaluate(before_mark Yr3(Yh(Yax op)),h)=(None,z) ->length_at z ev cur.
Theorem YjRo {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let p:=Yh(Yax op)in exists(en closed next last:state 64 F)result a b c d i j k l(fee delta:word 64),reached p s Ydc en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydc,en)=(Some(panSem.Return result),closed) /\ reached p s(YgdK op)next/\ evaluate(YgdK op,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ FLOOKUP(locals next)(strlit "out_start")=Some(Yjv a b c d) /\FLOOKUP(locals next)(strlit "out_size")=Some(Yjv i j k l) /\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n cur+w2n delta) /\ (YF en ev ->Yl en ev 32=panSem.Word cur ->Yl next ev 32=panSem.Word(cur+delta)%w/\YF next ev) /\ (YjRn op s ev cur ->length_at en ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YjRm op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Lift&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(YgdM op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
exists en,closed,next,last,result,a,b,c,d,i,j,k,l,fee,delta;split;[exact Reach|split;[exact Arg|split;[exact Expand|split;[exact(reached_trans _ _ _ _ _ _ Pay After)|split;[exact Tail|split;[exact(eq_trans OuterExit InnerExit)|]]]]]].
split;[rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off|].
split;[rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size|].
split;[exact Fee|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]].
split.
2:{ intro Writers;apply(Yge4 finish en ev cur(eq_sym Snapshot)).
destruct(Yhd _ _ _ _(YgdL op Op)_ _ _ _ _(reached_root _ paid)Body)as(caller&stop&Path&_).
destruct(YfM _ _ _ _ _ Path)as(z&Z&Frame).
rewrite Prefix in Z;injection Z as<-.
destruct(YfM _ _ _ _ _(Lift _ _ Path))as(early&Exec&Same).
exact(Yge4 early finish ev cur(eq_trans Frame(eq_sym Same))(Writers early Exec)). }
intros Active Length;split.
- unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(YgdH en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active Length Arg Expand).
- unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yap _ _(proj1 active_writer_table)(Ydc,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active).
Qed.
Theorem YjRp {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let p:=Yh(Yax op)in exists(expansion closed entry final:state 64 F)cost_result started off size delta,reached p s Ydc expansion/\Ya expansion(strlit "expand_by")delta/\ evaluate(Ydc,expansion)=(Some(panSem.Return cost_result),closed) /\ reached p s(Yh guestFn_generic_call)entry/\ evaluate(Yh guestFn_generic_call,entry)=(Some(panSem.Return started),final) /\(started=ValWord(n2w 1) ->Yj t=Yj final) /\ Ya entry(strlit "out_start")off/\Ya entry(strlit "out_size")size/\w2n delta<274877906944/\ (QaeO.YVK(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (size=n2w 0 \/w2n off+w2n size<=w2n cur+w2n delta) /\ (YF expansion ev ->Yl expansion ev 32=panSem.Word cur ->YF entry ev/\ Yl entry ev 32=panSem.Word(cur+delta)%w/\ (size=n2w 0 \/w2n off+w2n size<=w2n(Y8(memory entry)ev 32))) /\ (YjRn op s ev cur ->length_at expansion ev cur).
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run p.
destruct(YjRo op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(en&closed&next&last&result&a&b&c&d&i&j&k&l&fee&delta&At&Arg&Expand&After&Tail&Outer&Off&Size&Fee&Limit&Capped&Fits&Stored&Before).
destruct(Yget op next last a b c d i j k l rv Op(eq_trans(YlT _ _ _ _ After)(proj1 M))Off Size Tail)as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(reached_trans _ _ _ _ _ _ After Visit)as Site.
assert(Actual:Y6Q(Ypv op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Ypv op)))(snd(Ylp(Ypv op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Ygeu op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
assert(Exit:started=ValWord(n2w 1) ->Yj t=Yj final).
{ intros ->;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val&z' &u&A&L&B&K&Back).
rewrite Args in A;injection A as<-;rewrite LocalLook in L;injection L as<- <- <-;change(evaluate(Yh guestFn_generic_call,set_locals ls(dec_clock site))=(Some(panSem.Return val),z'))in B;rewrite Body in B;injection B as<- <-;rewrite TailRun in K;injection K as<-.
assert(End:snd(Ylp(Ypv op))=after_started)by(destruct Op as[->| ->];reflexivity).
rewrite End in TailRun;apply started_skip in TailRun;[rewrite Outer,Middle,Back,TailRun;reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
eexists en,closed,_,final,result,started,_,_,delta;split;[exact At|split;[exact Arg|split;[exact Expand|split;[exact Entry|split;[exact Body|split;[exact Exit|split;[exact Foff|split;[exact Fsize|split;[exact Limit|split;[exact Capped|split;[exact Fits|]]]]]]]]]]].
split;[|exact Before].
intros A L;destruct(Stored A L)as(Length&Enext);destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yl site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite Keep;[exact Length|intro Eq;apply Qa6.YdC in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
split;[exact Act|split;[exact Same|]].
change(Yhy i j k l=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy i j k l)<=w2n(theWord(Yl site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
Lemma YjRq {F} op(h t en:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->Yl h ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl h ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybl en ->YjRn op h ev cur ->YgcY en ev.
Proof.
intros Op M Fr Ev Gas Cap Len Roof Al Run R Helpers.
destruct(YjRp op h t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(x&closed&entry&final&exp_result&started&off&size&delta&At&Arg&Expand&Visit&Call&Exit&Off&Size&Limit&Capped&Window&Placed&Before).
pose proof(Ygf3 op h entry en Op(proj1 M)Visit R)as Eq.
subst entry.
destruct(Before Helpers)as(A&L).
exists off,size;exact(conj Off(conj Size(proj2(proj2(Placed A L))))).
Qed.
Corollary YjRr {F} op(h t en:state 64 F)ev rv: (op=244 \/op=250) ->mapped h ->YH ev ->YF h ev ->Yae h ev ->YZ h ->Yer h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybl en ->YjRn op h ev(Y8(memory h)ev 32) ->YgcY en ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R.
destruct(Yvx h ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
exact(YjRq op h t en ev _ _ rv Op M Fr Ev Gas Cap Len Roof Al Run R).
Qed.
End QczQ.
Module QczR.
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
Import Qbu Qb0 QT QbW QaF Qao Qfo QbE Qah QcM6 Qpx QQ Qac Qai QJ Qab QcYg QcRb QY QaK QN QG QAR Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QczL QFa Qgz QZ Qaa Qub.
Import Qbu QczN QczQ Qbo Qbe5 Qcl.
Lemma YjRs input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->YjRn op h ev(Y8(memory h)ev 32).
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:YfX op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Yi6r input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros pre Run.
assert(Same:before_mark Yr3(Yh(Yax op))=price_before(Yax op))by(destruct Lop as[->| ->];reflexivity).
rewrite Same in Run.
assert(Inv:YjRe h ev rec pre).
{ refine(YjRh start h pre h _ ev rec None Kind(proj1 M)Root Mh Fr Gap _ _ Run Logic.I).
2:{ change(YjRe(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv z At Full Enter Eval Good.
pose proof Full as(((St&Obs) &BG) &_).
destruct(YiLS input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At(conj(conj St(fun _ _=>eq_refl))BG)Enter Eval Good)as(((Next&_) &Bz) &Keep).
refine(conj(conj(conj Next _)Bz)_).
- intros q Watch;rewrite Keep;[exact(Obs q Watch)|].
destruct Watch as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- transitivity(Yl x ev 32);[|exact(proj2 Full)].
apply Keep;rewrite Yo by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St&_) &_) &Len).
split;[exact(proj1(proj1 St))|rewrite Len;apply Ybt].
Qed.
End QczR.
Module QczS.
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
Import Qbdm QbW Qao QQ Qqp QJ Qab QN QG Qk5 Qar QbwF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbdl QbdX Q19 Qbdj QbwO QbdT QFa QcpP QbN Qbz.
Lemma YjRt input ctxt s0 k(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ymv s ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpD s ev rec ->YgcY s ev ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YGp s t ev rec.
Proof.
intros D R M Arena Fr Gap St Args Chain N Log Fits Run.
pose proof(Ygc4 s t ev rec(proj1 M)Arena Fr Gap St Log Args Run)as Site.
pose proof(Ygcj s t ev rec tail root stack Chain N M Arena Fr Gap St Log Site)as Entry.
destruct(Ygcm input ctxt s0 k s t ev rec tail root stack D R Fr Gap Log Entry)as(child&cr&msg& (_&Cur&_) &_& (_&Words&_) &_&_&_&_&Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+rewrite Cur in Lookup;injection Lookup as<-;exact(Out Fits).
+exact(proj1(YhFD input ctxt s0 k s t ev rec D R M Arena Fr Gap St Args Run)fresh Lookup).
Qed.
End QczS.
Module QczT.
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
Import QN Ql9 QFa Qaj QZ Qao Q62 Qqh Qaa Qb9 QaI QaN QQ QuO Qa2 QT QH5 Qbm Qa60 Qcl QbDs Qbn Qbbs QCe QaD Qsu Qam QbW Qk5 QbDp Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjRu {F}(o s:state 64 F)ev rec:=YdO o s ev rec/\record_words o s rec.
Lemma YjRv {F}(o s t:state 64 F)ev rec:Yx t=Yx s ->YjRu o s ev rec ->YjRu o t ev rec.
Proof.
intros E(B&W);split;[exact(Ysj o s t ev rec E B)|].
intros i I;unfold Yl;rewrite(f_equal fst E:memory t=memory s);exact(W i I).
Qed.
Lemma YjRw {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(forall i,List.In i Ykh ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YjRu o s ev rec ->YjRu o t ev rec.
Proof.
intros Fr Gap Gl Keep(Bank&Old);split;[exact(Yfx8 s t o ev rec Fr Gap Gl Keep Bank)|].
intros j J;unfold Yl;rewrite Keep;[exact(Old j J)|].
intros i I E;apply(f_equal(@w2n 64))in E.
assert(i<=216)by(cbv[Ykh List.In]in I;intuition lia).
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YjRx {F}(s t o:state 64 F)ev rec a e:Ywn Ykh a e=true ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YjRu o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBC _ _ _ s ev dst v Safe(proj1(proj1(proj1(proj1 Bs))))A V)as(i&scalar&In& -> & ->).
exact(YjRw s t o ev rec Fe Gap(proj2(Ybm _ _ _ _ Run)) (fun addr Away=>proj2(proj2(YbQ _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.
Lemma YjRy {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(Yqz,s)=(None,t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1(proj1 Bs))))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbN k _(YbK k 3)(Yqz)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YjRw s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[Yqz evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycn s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yaya entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybt entry ev 64)(Ybt entry ev 72)(Ybt entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykh List.In];auto 8.
Qed.
Lemma YjRz {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YKe,s)=(r,t) ->YaZ r ->YjRu o t ev rec.
Proof.
intros M Fr Gap(Q&W)Run Flow;split.
- exact(YfxB s t o ev rec r M Fr Gap Q Run Flow).
- intros i I;transitivity(Yl s rec i);[|exact(W i I)].
exact(YgXH YKe s t ev rec 2 r reject_push_effect M Fr Gap(proj1 Q)Run Flow(rec+n2w i)%w(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.
Lemma YjS0 {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YR8,s)=(Some(panSem.Return rv),t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaE(Yvo 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvo 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqz _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YjRx s u o ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YjRx u v o ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YjRy v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YjRz w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.
  Theorem YjS1 {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YjRu s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfQq s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjRu s u ev rec).
{ apply(YjRw s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in*;tauto. }
pose proof(YjS0 u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(YjRv s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
End QczT.
Module QczU.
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
Import QT QU Qf6 Qgz Qub Qem QaF QbK Qao QaG Qfo QQ Qbd Qaz QJ Qab Qa9B QgH QN QKi Qap QfN QbwF QbwI Qa6 QZ Qbz.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbrs QbWa QbwJ Qbvp Qbvq QAt Qbz.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpP Qbbn QbM.
Definition YjS2(a y:S)ev rec:=YF y ev/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y/\ (forall i,i=72 \/i=80 ->Yl y rec i=Yl a rec i).
Definition YjS3(a:S)op ev rec lower:= (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->lower<=clock y ->YGp a y ev rec) /\ (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->lower<=clock y ->YjS2 a y ev rec).
Lemma YjS4 op(a out:S)ev rec lower:List.In op[240;241;242;244;245;250] ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YjS3 a op ev rec lower ->evaluate(Yz,a)=(None,out) ->lower<=clock out ->YGp a out ev rec.
Proof.
intros Kind Fetch M Fe Gap(Success&Failed)Call Time.
pose proof(reached_root Yz a)as Site.
set(en:=YaY a(n2w op)).
pose proof(YiG Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN0 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNr op Valid))as Fn.
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAR Yz a en z op _ _ rv(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YGp a(Yj z)ev rec).
rewrite Fin;apply(Success x y val Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Visit Call Eval)).
- destruct(YAQ Yz a en z op _ _ exn(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Both:YjS2 a z ev rec).
{ change(YjS2 a(Yj z)ev rec).
rewrite Fin;apply(Failed x y exn Visit Eq Eval).
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Visit Call Eval)). }
destruct Both as(Ez&Cz&Bz&Slots).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(YGp a(Yj out)ev rec).
rewrite End;change(YGp a u ev rec);split.
+intros i I;unfold Yl;rewrite Words by exact(proj2(YBl ev rec i Fe Gap I)).
exact(Slots i I).
+intro No;exfalso;apply No;unfold YF;rewrite Keys by(now left);exact Ez.
Qed.
End QczU.
Module QczV.
Import QczQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbYc QbDw QFI QPc QbWa QT Qao QaG Qfo QaM QQ QbM Qjy Qbd Qac Qai QJ Qab Qly QY QN QG Qk5 QFf QbwF QbwT QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwS QbwK QbwO QbW Qbz Qbed Qfs.
Import BBCopy QZ QT Qao QaG Qfo QbE QQ QJ Qbu QN Qk5 Qar.
Import Qqh QczS QczT QcpP QFa Q19 Qbbs QbN QFI QbDw Qbdl QhM.
Lemma YjS5(en mid post fin t:S)ev rec flag rv:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaC en ev rec ->evaluate(Ybl,en)=(Some(panSem.Return flag),mid) ->flag<>ValWord(n2w 1) ->Yj post=Yj mid ->mapped post ->evaluate(QFI.after_started,post)=(Some(panSem.Return rv),fin) ->Yj t=Yj fin ->YGp en t ev rec.
Proof.
intros M Fr Gap St Call Reject Fp Mp Tail Exit.
destruct(YjS1 en mid ev rec flag M Fr Gap St Call Reject)as(_&Live).
assert(Post:YjRu en post ev rec).
{ change(YjRu en(Yj post)ev rec);rewrite Fp;exact Live. }
change(YGp en(Yj t)ev rec);rewrite Exit;change(YGp en fin ev rec).
destruct Post as(Bank&Words);split.
- intros i I;assert(Small:i<=96)by lia;transitivity(Yl post rec i);[|apply Words;lia].
exact(YgXH _ post fin ev rec 1 _ started_tail_checked Mp Fr Gap(proj1 Bank)Tail Logic.I(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))).
- intro Bad;exfalso;apply Bad.
exact(proj1(proj1(proj1(YOC post fin en ev rec _ 1 _ started_tail_checked Mp Fr Gap Bank Tail Logic.I)))).
Qed.
Lemma YjS6 input ctxt s0 k lower(a h t:S)op ev rec tail root stack rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Yae h ev ->YZ h ->Yer h ->nested_frames root stack((ev,rec)::tail) ->YjRn op h ev(Y8(memory h)ev 32) -> (forall pre,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) ->YaH pre ev rec tail/\YaC pre ev rec/\YpD pre ev rec/\record_words a pre rec) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->lower<=clock t ->YGp a t ev rec.
Proof.
intros D start U P Hit Kind M Fr Gap Ev Buffer Arena Copy Nest Helpers Prefix Run Time.
set(f:=Yax op)in*.
assert(Args:fst(Ylp(Yh f))=fst(Ylp(Ypv op)))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(unfold f;destruct Kind as[->| ->];reflexivity).
destruct(YfR2 op _ h t rv Kind Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre Pre)as(Chain&Stack&Log&Words).
pose proof(YeB pre en ev rec(eq_sym Data)Stack)as St.
pose proof(path_mapped _ _ _ _ M R)as Men.
assert(Pub:YGp en t ev rec).
{ destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exact(YjS5 en mid post fin t ev rec flag rv Men Fr Gap St E Fail Fp Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
pose proof(Ya8 _ _ _ _ _ _ _ _ R Run E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P Reach ltac:(lia))as Ga.
pose proof(YjRr op h t en ev rv Kind M Fr Ev Buffer Arena Copy Run R Helpers)as Fits.
change(YGp en(Yj t)ev rec);rewrite Eq.
refine(YjRt input ctxt s0 k en mid ev rec tail root stack D Reach Men Ga Fr Gap St Q _ Nest _ Fits E).
- refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
exact(YhF pre en ev rec _(eq_sym(f_equal fst Data:memory pre=memory en))(proj2(proj2 Chain))).
- intros l Cell;apply Log;unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
split;[|exact(proj2 Pub)].
intros i I;rewrite(proj1 Pub i I);unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);apply Words;lia.
Qed.
End QczV.
Module QczW.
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
Import QN QFa Qaj QZ Qao Q62 Qqh Qaa QQ QuO QT QbDs Qbbs QCe Qsu Qam QbW Qk5 Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbYg QZ Ql3 QbW Qaa Qao Q62 Qqh QQ QfP Qac QN Qk5 QbDx Qar Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QczT QfP.
Local Example refund_quiet_l:evm_free YeZ Yqz=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YjS7 {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjRu o s ev rec ->evaluate(YR8,s)=(Some(Exception evm_tag rv),t) ->YjRu o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YGY(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGY Yqz _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(YjRx s u o ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(YjRx u v o ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YjRy v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YjRz w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.
Lemma YjS8 {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YaC s ev rec ->evaluate(Ybl,s)=(Some(Exception evm_tag err),t) ->YjRu s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfR4 s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YjRu s u ev rec).
{ apply(YjRw s u s ev rec Fr Gap Gl);[|exact(conj(conj Sx(fun a _=>eq_refl))(fun i _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in*;tauto. }
apply(YjRv s last t ev rec).
{ unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity. }
destruct Cases as[->| ->].
- exact(YjS7 u last s ev rec err Mu Fr Gap Iu Branch).
- assert(Gu:YZ u)by(unfold YZ,YaI in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
split;[exact(YfxK u last s ev rec err Mu Fr Gap Gu Au(proj1 Iu)Branch)|].
intros i I;transitivity(Yl u rec i);[|exact(proj2 Iu i I)].
apply(proj2(YgR1 u last rec err Mu Gu Au Branch));right.
rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QczW.
Module QczX.
Import QczQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbYc QbDw QFI QbWa QT QaF Qao QaG Qfo QaM QQ QbM Qjy Qbd Qac Qai QJ Qab Qly QY QN QG QFf QbwF QbwT QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwS QbwK QbwO QbW Qbz Qbed Qfs.
Import BBCopy QZ QT Qao QaG Qfo QbE QQ QJ Qbu QN Qar.
Import Qqh QczS QcpP QFa Q19 Qbbs QbN QFI QbDw Qbdl.
Import QczU QczV QczW Ql3 Qbn Qa3 Qgz Qhw Qio.
Lemma YjS9 input ctxt s0 k lower(a:S)op ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=244 \/op=250) ->mapped a ->Yae a ev ->YZ a ->Yer a ->YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpD a ev rec -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->YjRn op h ev(Y8(memory h)ev 32)) -> (forall h pre r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Ydw(Yh(Yax op)),h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88)) ->YjS3 a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev&Cur&Chain)Nest Log Help Prefix.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- intros h t v R Eq Run Time.
refine(YjS6 input ctxt s0 k lower a h t op ev rec tail root stack v D U P(reached_trans _ _ _ _ _ _ Site R)Kind(path_mapped _ _ _ _ M R)Fr Gap _ _ _ _ Nest(Help h R Eq)_ Run Time).
+change(YF(Yj h)ev);rewrite Eq;exact Ev.
+change(Yae(Yj h)ev);rewrite Eq;exact Buffer.
+change(YZ(Yj h));rewrite Eq;exact Arena.
+change(Yer(Yj h));rewrite Eq;exact Copy.
+intros pre Pre.
destruct(Prefix h pre None R Eq Pre Logic.I)as(((St&Obs) &_) &Words&Same).
refine(conj(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_))(conj St(conj _ Words))).
*apply(Yqt a pre ev rec _ _ Chain(proj1(YqG _ _ _ _ _ Nest))).
intros p I;rewrite(Obs p I);exact(f_equal(fun z=>memory z p)Eq).
*intros l Cell;apply Log;rewrite<-(Same eq_refl);exact Cell.
- intros h t err R Eq Run Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
set(f:=Yax op)in*.
assert(Args:fst(Ylp(Yh f))=fst(Ylp(Ypv op)))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(unfold f;destruct Kind as[->| ->];reflexivity).
assert(Live:YaC t ev rec/\record_words a t rec).
{ destruct(YfR3 op _ h t err Kind Args Cut Mh Run)as[Early|(pre&en&mid&Pre&Data&Visit&Q&E&Exit)].
- destruct(Prefix h t _ R Eq Early eq_refl)as(((St&_) &_) &Words&_);exact(conj St Words).
- destruct(Prefix h pre _ R Eq Pre Logic.I)as(((St&_) &_&Ga) &Words&_).
pose proof(YeB pre en ev rec(eq_sym Data)St)as Se.
assert(Ge:YZ en).
{ unfold YZ,YaI in*;rewrite<-(f_equal snd Data:globals pre=globals en);exact Ga. }
pose proof Ge as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof Se as(_& (base&cap&top&_&_&T&B&_) &_).
rewrite Sp in T;injection T as<-.
assert(Ar:child_arena en rec)by(exists fp,sp;auto).
destruct(YjS8 en mid ev rec err(path_mapped _ _ _ _ Mh Visit)Fr Gap Ge Ar Se E)as((Active&_) &Keep).
change(YaC(Yj t)ev rec/\record_words a(Yj t)rec).
rewrite Exit;split;[exact Active|].
intros i I;change(Yl mid rec i=Yl a rec i);rewrite(Keep i I).
unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact(Words i I). }
destruct Live as(( (A&C&Empty&_) &_) &W).
refine(conj A(conj C(conj Empty _)));intros i I;apply W;lia.
Qed.
End QczX.
Module QczY.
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
Import Qb0 QT QbW QaF Qao QbE Qah QcM6 Qpx QQ Qac Qai QJ Qab QcYg QcRb QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QczL QFa Qgz Qub.
Import QczM QczR QczX QczU QcpP Q19 QbN Qbz BBCopy.
Lemma YjSA tail root stack input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaC a ev rec ->Yae a ev ->YZ a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yer a ->YpD a ev rec ->YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YGp a u ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Copy Log Chain Nest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YjS4 op a u ev rec lower _ Fa Ma Fr Gap _ Body Low).
- destruct Lop as[->| ->];cbn[List.In];tauto.
- exact(YjS9 input ctxt s0 k lower a op ev rec tail root stack D U P Site Lop Ma Pb Arena Copy Chain Nest Log(YjRs input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2) (fun h pre r R F=>YjRb input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h R F pre r)).
Qed.
End QczY.
Module QczZ.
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
Import QN QJ QG QaH Qbq QaR Qa4 FrameIterationWork Qcot QjS QcI Qti QbT Qam QaF Qab Qcow Ql9 Qcp9 Qar BBCopy QaG QkE QcpB Qaz Qap Qcp Qkr Qb5 QCW QbN Qbz QbW QbE Qkg QpO QcpP Qai QdU Qrt QgR Qzy Qiv QczY Q19 QhM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Definition YjSB(start:St)cut:=forall head x y,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->YX3 x ->~YmL head ->YbZ start x ->Yj3s start head(cut+1+1) ->forall pc u(b:word 8),let site:=Ybj(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz site ->eval site Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,site)=(None,u) ->Yj y=Yj u ->Yj4I(w2n b)=false ->Yq0(w2n b)=false -> ~Yj5W b ->w2n b<>64 ->YZ site ->Yer site -> (forall ev,YF site ev ->YMh(memory site)ev=true) ->List.In(w2n b)Yj5c ->~(160<=w2n b<=164) ->w2n b<>93 ->w2n b<>71 ->cut+1<=clock u ->~(w2n b=49 \/w2n b=63 \/w2n b=59) ->w2n b<>60 ->w2n b<>84 ->forall j,source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Yfd site b ->Yr0(dec_clock x)y j ->List.In(w2n b)[240;241;242;245] ->forall ev rec tail root stack,YaH x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaC x ev rec ->Yae x ev -> (qbb site ev rec u \/YWP start site site u ev rec tail cut) ->YGp site u ev rec.
Theorem YjSC input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YjSB start cut ->Yj6G start cut.
Proof.
intros D start U P Rest.
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
destruct(classic(w2n b=244 \/w2n b=250))as[Op|OtherOp].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _ ev rec tail root stack Chain Nest Ex Bf Result).
cbn[List.In]in Kind|-*;intuition. }
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct Live as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&LL&_&Past&Active&_).
destruct(Past x Pre On ltac:(lia))as(Hist&Here).
destruct(Active x Hist On ltac:(lia))as(_& (Full&Floors&Own&_) &_&Journal).
destruct(Journal Pre Here site eq_refl)as(RM&Floor&_&_&AW&Core&_).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygk x site root stack ev rec tail l Nest eq_refl eq_refl X0)as X.
destruct(YX5 x pc ev rec bs pl rows n bo arr tx log _ msg fence first(Ypd bs pl rows n bo arr tx log _ msg fence first site(dec_clock x)eq_refl AW)(proj1 X))as(_&Links&W1&W2).
pose proof RM as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k site bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ site _ _ _ _ _ _ _ _ _ _ _ _ RM Core)as Handles.
assert(Ba:Yae site ev)by(change(Yae(Yj site)ev);exact Bf).
exact(YjSA tail root stack input ctxt s0 k cut site u(w2n b)ev rec bs pl rows n bo arr tx log _ msg fence first D U P Site Call ltac:(lia)Op Fetch Fe Gap(proj1 X)Ba Arena RM(conj Floor(conj Order Handles))Links W1 W2 Copy(YQK site ev rec(proj1(proj1(proj2 X)))) (conj(proj1 Chain)(conj(proj1(proj2 Chain))(YhF x site ev rec _ eq_refl(proj2(proj2 Chain)))))Nest).
Qed.
End QczZ.
Module Qcza.
Import QcbV QcbW Qfo QcbX QjE QcZf Qrt QqA Qcbn Qig QdA QJD Qas Qh2 QdU QaF QbN QbE Qah QaE Qpx QQ Qbz Qac Qai QJ Qer QlH Qcbo Qcbp QcbY Qlq QJR Qf1 Qvv Qfp QeC QN QG Qaw QcJq QbVP Qya Qd3 QaU QccA QccB QcZc QkO Qlr QcB QaC Qdv QbU QeP.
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
Import QaC QdA QeP Qas QT Qh2 QdU Qan QaF Qao QbE Qah QaE Qfs QdH QQ QbM Qac Qai QJ Qab Qer QcUk QcKg Qf1 Qvv Qfp QcUe QcUy QcUh QcKx QeC QN SiteTracker QG Qay QaT Qco.
Import QcV1 QccM QccN QlH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcaX Qar Qlf QuQ.
Theorem YjSD op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yae s ev ->YcC bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfZ bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykq s bs tx msg fence first ev ->Ytc s msg ->Ys2 s bs tx msg fence first ->YbF s log ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbE u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfw dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor ->Yf5 chosen s ->Yfw dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgO start Yz s ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->forall pre,evaluate(YeI op,h)=(None,pre) ->Yaw pre.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yf5 sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yur bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(Yey s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yj2 input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnZ s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjn q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yiip s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YYM bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yyz s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(YvQ start s lower M(Qaw.Yac _ _ _ D)U Pair Site ltac:(lia))as Arena.
assert(Ah:YZ h)by(change(YZ(Yj h));rewrite E;exact Arena).
pose proof(Yigu tag input ctxt s0 k lower s t h z op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Fr Gap(proj1 X)Buf Ah Arena Incl Room(pinned_frame tag s h bs pl rows n bo arr tx log buf msg fence first ws kb O ltac:(lia)ltac:(lia)E Pin) (conj Gh(YoC _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(fun b len H=>or_introl H))as Prefix.
intros pre Eval;destruct(Prefix pre None Eval Logic.I)as(_&_& ((_&Links) &_) &_);exact Links.
Qed.
End Qcza.
Module Qczb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBj QZ QT Qpm QU Qaa Qao QaI Qb9 QVd QFE QDc Qbn QbO1 Qkg Qte QQ QuM Qac QJ Qaj QlW QN Qkj Qak QaA Qaq.
Import QAe Qbc QfX QpN QfM SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Q9f Qbbs.
Lemma YjSE ev rec off i:YH ev ->w2n rec+104<=w2n ev ->off<=96 ->i<=216 -> (rec+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Loc I E;apply(f_equal(@w2n 64))in E.
change(w2n ev+280<=2965299200)in Roof.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YjSF {F} off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Yl z rec off=Yl x rec off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEo F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBb _(Yn2 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9I entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yl;apply Keep;intros i In.
apply(YjSE ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.
Lemma YjSG {F} off(s t o:state 64 F)ev rec stmt r bound:Yjp YL7 bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s -> (forall site f args,bound f=true ->YfXz f=false ->YN site f args ->YhW stmt s(Y2h rec off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Y2h rec off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yl x rec off=Yl s rec off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(Yqf o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(Yqf o x z ev rec E H)|unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YF1 bound f=true ->YN site f args ->YhW stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yug;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfXz f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
unfold YfXz in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YXD _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
exact(proj2(YgXG _ s ev rec(rec+n2w off)%w _ M Fe Gap(or_introl(ex_intro _ off(conj Loc eq_refl)))site f args Stack Here x p ls rt r0 z At(conj(proj1(proj1 Ix))Slot)Enter Body Fl)).
+apply bool_decide_spec in Credit;subst f.
split;[exact(YfxV _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXq Look)as ->.
rewrite<-Slot;unfold Yl.
apply(YHG(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YjSE ev rec off i Fe Gap Loc);cbn in I;intuition lia.
}
refine(YetV stmt s Q Same(fun p=>YL7 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(YdD _(Yb3 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YL7 in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXi in Rc;subst q.
exact(conj(Yfxk x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YjSF off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(Yfxl x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yl.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body)));apply(YjSE ev rec off i Fe Gap Loc);cbn in In;intuition lia.
Qed.
Lemma YjSH {F} off(s t o:state 64 F)ev rec stmt r: (stmt=YAd \/stmt=YCS) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->off<=96 ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yl t rec off=Yl s rec off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yjp YL7 YfXz stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YjSG off s t o ev rec stmt r YfXz Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
End Qczb.
Module Qczc.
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
Import QaD QuQ Q3q Qbg4 Qcx QyV QjP QZ QT Ql3 QU QbW Qao Qfo QFI QaU QCS QFE QDc QRN Qbn QbO1 Qkg Qqh QaM QQ QfP Qbd Qac QcNy QJ Qab Qaj QN Qkj QSE QcG.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qczb QcpP QczT QczW Qbbs QbeF Qbdj.
Definition retained(e t:S)rec:=forall i,i=72 \/i=80 ->Yl t rec i=Yl e rec i.
Lemma YjSI(e t:S)ev rec op r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall pre rr,evaluate(YeI op,e)=(rr,pre) ->YaZ rr ->rjbL e ev rec pre/\retained e pre rec) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YBk en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeI op,e)=(None,pre) ->caller_path Yb5 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFD v en -> (Ygdt v ev ->YgcY en ev) ->(exists rv,r=Some(panSem.Return rv)) ->YGp en mid ev rec) ->YGp e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec).
Proof.
intros Op M Fe Gap Prefix Ready Run Fl Success.
assert(Local:YaC t ev rec ->retained e t rec ->YGp e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec)).
{ intros St W;split;[split;[exact W|intros Bad;exfalso;exact(Bad(proj1(proj1 St)))]|auto]. }
set(p:=Yh(Yax op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb5 nil p=Some tgt/\ tgt=Seq(If YAI reject pay)QFI.after_started/\ QcG.falls_through(If YAI reject pay)=true/\ (reject=YAd \/reject=YCS) /\(pay=cc_pay \/pay=YvP)).
{ unfold p;destruct Op as[->| ->].
- exists YTU,YCS,YvP;destruct call_cut as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YTV,YAd,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeI op,e)=(r,t) \/exists u last,caller_path Yb5 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(Yhd _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YEM _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaZ r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(Local(proj1 B)Pointer)|].
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:retained e u rec).
{ intros i I;unfold Yl;rewrite<-(f_equal fst Data:memory pre=memory u);exact(Slot i I). }
assert(Done:YaC last ev rec ->retained u last rec ->YGp e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec)).
{ intros St W;apply Local;[exact(YeB last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last);exact(eq_trans(W i I)(K i I)). }
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YAI reject pay,u)=(None,m) /\ evaluate(QFI.after_started,m)=(r,last)) \/exists err,evaluate(If YAI reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaE _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:YaC m ev rec ->retained u m rec ->YGp e t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec)).
{ intros St Same;apply Done.
- exact(proj1(YOC m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)).
- intros i I;assert(Small:i<=96)by lia;transitivity(Yl m rec i);[|exact(Same i I)].
exact(YgXH _ m last ev rec 1 _ started_tail_checked Mm Fe Gap St TailRun Flow(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
apply Tail.
2:{ intros i I;exact(YjSH i u m e ev rec _ None Kr Mu Fe Gap ltac:(lia)Q IfRun Logic.I). }
destruct Kr as[->| ->].
*exact(proj1(proj1(YfxP u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(Yfxa u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(Ygdu pay _ _ _ _ ev Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses&Fits).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y4R m last _ Hs TailRun)as(v& ->).
split;[|intros err Bad;discriminate Bad].
change(YGp e(Yj t)ev rec).
rewrite Exit,(QFI.started_skip m last v Hs TailRun).
change(YGp e(Yj m)ev rec);rewrite SFm.
pose proof(Success en mid Inner Ien(Y5I _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data))Call pre u tgt Exec Path Data MGen Addresses Fits(ex_intro _ v eq_refl))as Pub.
split;[|exact(proj2 Pub)].
intros i I;transitivity(Yl en rec i);[apply(proj1 Pub);exact I|].
unfold Yl;rewrite(f_equal fst MGen:memory en=memory u);exact(K i I).
*destruct(YjS1 en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_& (St&_) &Words).
apply Tail;[exact(YeB mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+apply Done.
2:{ intros i I;exact(YjSH i u last e ev rec _ _ Kr Mu Fe Gap ltac:(lia) (conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl). }
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(YfxQ u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(Yfxb u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj last=Yj mid).
{ destruct Kp as[->| ->];[exact(YfXp _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfY2 _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YjS8 en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)as((St&_) &Words).
apply Done;[exact(YeB mid last ev rec(f_equal(@Yx HostMemory.HostMemory)SF)St)|].
intros i I;unfold Yl;rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),<-(f_equal fst MGen:memory en=memory u);apply Words;lia.
Qed.
End Qczc.
Module Qczd.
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
Import Qbdm QbW Qao QQ QJ Qab QN QG Qk5 Qar QbwF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbdl QbdX Q19 Qbdj QbwO QbdT QFa QcpP QbN Qbz.
Import Qbwh Qbg6 Qbg7 Qai Qbg4.
Lemma YjSJ input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybl s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->YBk s ->YB QG.entry_call(set_clock k s0)lower ->YA QG.entry_call(set_clock k s0)lower ->lower<=clock t ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpD s ev rec ->YgcY s ev ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YGp s t ev rec.
Proof.
intros D R M Arena Fr Gap St Rows U P Time Chain N Log Fits Run.
pose proof(YgiP s s t ev rec tail root stack M Arena eq_refl Fr Gap St Chain N Log Rows Run)as Entry.
destruct(YgiR input ctxt s0 k lower s t ev rec tail root stack D U P Time Run R Fr Gap Log Entry)as(child&cr&msg& (_&Cur&_) &_& (_&Words&_) &_&_&_&_&Out).
split.
- intros i I;apply Words;lia.
- intros _ fresh Lookup;split.
+rewrite Cur in Lookup;injection Lookup as<-;exact(Out Fits).
+exact(proj1(YhFi input ctxt s0 k lower s t ev rec D R M Arena Fr Gap St Rows U P Time Run)fresh Lookup).
Qed.
End Qczd.
Module Qcze.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbYc QbWa QT QaF Qao Qfo QaM QQ QbM Qbd Qac Qai QJ Qab QY QN QG QbwF QbwT QbwI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbwS QbwK QbwO QbW Qbz Qbed Qfs.
Import BBCopy QZ QT Qao Qfo QbE QQ QJ QN Qar.
Import Qqh QczS QcpP QFa Q19 Qbbs QbN Qbdl.
Import QczU QczV Qbn Qa3 Qgz Qhw Qio.
Import Qczc Qczd QcNy QaU QuQ QbeF QaM QyV QfP.
Lemma YjSK input ctxt s0 k lower(a:S)op ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=241 \/op=242) ->mapped a ->Yae a ev ->YZ a ->Yer a ->YaH a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YpD a ev rec -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->QcNy.paid_ready h(Yax op)) -> (forall h t rv,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->forall v tgt,caller_path Yb5 tgt v(Yh(Yax op))h ->Ygdt v ev) -> (forall h pre r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(YeI op,h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\record_words a pre rec/\(r=None ->Yl pre ev 88=Yl a ev 88)) ->YjS3 a op ev rec lower.
Proof.
intros D start U P Site Kind M Buffer Arena Copy(Ev&Cur&Chain)Nest Log Ready Fit Prefix.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Body:forall h t r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->lower<=clock t ->YGp a t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec)).
{ intros h t r R Eq Run Fl Time.
pose proof(path_mapped _ _ _ _ M R)as Mh.
assert(Step:YGp h t ev rec/\ (forall err,r=Some(Exception evm_tag err) ->YaC t ev rec)).
{ refine(YjSI h t ev rec op r Kind Mh Fr Gap _(Ready h R Eq t r Run Fl)Run Fl _).
- intros pre rr E L;destruct(Prefix h pre rr R Eq E L)as(I&W&_).
split;[exact I|];intros i J;transitivity(Yl a rec i);[apply W;lia|].
exact(eq_sym(f_equal(fun z=>Yl z rec i)Eq)).
- intros en mid Inner((St&Obs) &_&Ga)Rows E pre v tgt Exec Path Data Same Addr Output(rv& ->).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ R Inner))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Inner Run E)as Le.
refine(YjSJ input ctxt s0 k lower en mid ev rec tail root stack D Hit(path_mapped _ _ _ _ Mh Inner)Ga Fr Gap St Rows U P ltac:(lia)_ Nest _(Output(Fit h t rv R Eq Run v tgt Path))E).
+refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Yqt a en ev rec _ _ Chain(proj1(YqG _ _ _ _ _ Nest))).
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
End Qcze.
Module Qczf.
Import QaU.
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
Import QuQ Qbfw QdA Qb0 QZ QT QdU QaF QcNK QaG Qfo QbE Qah Qbn Qpx QQ QbM Qbz Qbd Qac QcNy Qai QJ Qab QcQu QcVP QcVQ QcVY QcP4 QcOt Q6p QcQv QFy QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcze QczU QcpP QcaZ Qco QbeB QbeL Q19 QFa QbN BBCopy QuQ Qqh QaG Qbo Qbe5.
Lemma YjSL input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->YaH a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yaq=Some(ValWord(n2w op)) ->Yer a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->Ygdl op h ev/\ (forall z,evaluate(before_mark Yr3(Yh(Yax op)),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32) /\ (forall pre rr,evaluate(YeI op,h)=(rr,pre) ->YaZ rr ->rjbL h ev rec pre/\record_words a pre rec/\ (rr=None ->Yl pre ev 88=Yl a ev 88) /\ (rr=None ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yaw pre))) ->YGp a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->forall final res,evaluate(Yh(Yax op),e)=(res,final) ->Yah res ->QcNy.paid_ready e(Yax op)).
{ intros e Rl Fe final res RunEnd FlowEnd pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Prefixes e Rl Fe)as(_&_&Pre).
destruct(Pre pre None Prefix Logic.I)as(_&_&_&LinksPre).
destruct(Yigw input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log e Rl Fe pre Prefix(LinksPre eq_refl final res RunEnd FlowEnd))as(Tables&Journal&Key).
exact(Y0m e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
refine(YjS4 op a u ev rec lower _ Fetch M Fr Gap _ Body Low).
- destruct Op as[->| ->];cbn[List.In];tauto.
- refine(YjSK input ctxt s0 k lower a op ev rec tail root stack D U P Site Op M Pb Arena Copy Chain Nest(YQK a ev rec(proj1(proj1(proj2 X))))Ready _ _).
+intros h t rv R H Run v tgt Path.
destruct(Prefixes h R H)as(Sender&Watch&_).
pose proof(path_mapped _ _ _ _ M R)as Mh.
refine(YgeA op h t v ev rv tgt Op Mh Fr _ _ _ _ Run Watch Path _).
*change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Ex)).
*change(Yae(Yj h)ev);rewrite H;exact Pb.
*change(YZ(Yj h));rewrite H;exact Arena.
*change(Yer(Yj h));rewrite H;exact Copy.
*intros next;exact(Ygdm op h next v ev rec tgt Op(proj1 Mh)Fr Gap Sender).
+intros h pre r R H E Fl.
destruct(proj2(proj2(Prefixes h R H))pre r E Fl)as(I&W&K&_).
exact(conj I(conj W K)).
Qed.
End Qczf.
Module Qczg.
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
Import QN Qqh QFa Qaj Qao Qaa Qb9 Qbn QJ QG QT QQ Qjy Qaq QbD QBj QsY Qff Qac QeU Qbbs QyJ Qkj Qbc QAe QNz Qak QqB Qcl Qbu QfP QlW QgS QkX QiH Qq0 Qzn QhK.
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
Import Qbc QuQ QyV QBj QT Qaa Qao Qb9 Qfo QVd QDc Qbn QsY QbO1 QKH Qqh QAe QQ Qjy Qff Qac Q3F Qaq QJ QbD QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcOs QczL QcVa QuQ QyV.
Import QKN Qbo.
Lemma YjSM(stmt:prog 64) (start e y o:state 64 HostMemory.HostMemory)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->Y9s(YeI op)e o ev rec site f args) -> (stmt=YeI op \/stmt=before_mark sender_site(YeI op)) ->YjRY o ev rec e ->evaluate(stmt,e)=(r,y) ->YaZ r ->YjRY o ev rec y.
Proof.
intros Op Cs Root M Fe Gap Writers Choice Ie Run Flow.
assert(Check:Yjp Yni(effect_function(YiEb op)5)stmt=true).
{ destruct Choice as[->| ->];destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked|vm_compute;reflexivity|vm_compute;reflexivity]. }
assert(Lift:forall site f args x,reached stmt e site x ->YN site f args ->exists site',reached(YeI op)e site' x/\YN site' f args).
{ intros site f args x At Here;destruct Choice as[->| ->];[exists site;auto|].
exact(YgX sender_site _ _ _ _ _ _ _ _(reached_root _ _)At Here). }
set(Q:=YjRY o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(setup_data o x z ev rec E)).
assert(Wr:forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YcR stmt e Q site f args).
{ intros site f args W Ne H x p ls rt r0 z At Ix Enter Body Fl.
destruct(Lift site f args x At H)as(node&Full&Here).
destruct(Writers node f args W Ne Here x p ls rt r0 z Full(proj1 Ix)Enter Body Fl)as(Post&Keep).
refine(YjRZ x z o ev rec Fe Gap Ix Post _).
intros q Low _ _ _;exact(Keep q Low). }
refine(YBB _ e Q T _(Yp0 _ _ Q T(YiEb op)_ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here.
destruct(YsJ f)eqn:Base.
2:{ pose proof Base as FalseBase.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YFk f=true)in B||change(cc_bnd f=true)in B;unfold YFk,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
+assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here).
+assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here).
+exact(Wr site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
+exact(Wr site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
+intros x p ls rt r0 z At Ix Enter Body Fl.
refine(YjRZ x z o ev rec Fe Gap Ix(YfxU _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)_).
intros addr Low _ _ Case.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
apply(YHG(set_locals ls(dec_clock x))z ev _ YbOU r0(proj1 Mx) (proj1(proj1(proj1(proj1(proj1 Ix)))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct Case as[Lo| ->];rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
intros x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Words&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
assert(Step:YcP f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|];split.
- intros i I;exact(proj2(YgXG _ e ev rec(rec+n2w i)%w _ M Fe Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(Words i I))Enter Body Fl)).
- destruct(YiVP x ev rec 88 Fe Gap Sx eq_refl)as(K&_&_&_&_&Apart&_).
exact(proj2(proj2(YDD _ e ev rec(ev+n2w 88)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
pose proof(proj1(proj1 Sx))as Ev.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Writer].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(YjRZ x z o ev rec Fe Gap Ix _ _).
2:{ intros a _ _ _[A| ->];apply Mem;left;[lia|rewrite Yo by lia;lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Wr site f args(or_introl Writer)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Lift site _ args x At Here)as(node&Full&Hr).
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Root Full Hr)as(site' &Root' &Here').
refine(YjRZ x z o ev rec Fe Gap Ix(YGO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Live Enter Body Fl)_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root'|];destruct site';cbn[YN]in Here';try contradiction;destruct Here' as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros a A B1 B2 _;exact(Hz a A B1 B2).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(setup_store x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qczg.
Module Qczh.
Import QaU.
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
Import QuQ Qbfw QdA Qkp Qb0 QZ QT QdU QaF QcNK QaG Qfo QbE Qah Qbn Qpx QQ QbM Qbz Qbd Qac QcNy Qai QJ Qab QcQu QcVP QcVQ QcVY QcP4 QcOt Q6p QcQv QFy QY QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcze QczU QcpP QcaZ Qco Q19 QFa QbN BBCopy QuQ Qqh QaG Qbo Qbe5.
Import QKN Qkp Qcx Qaa Qczf QWC Qczg QczL.
Lemma YjSN input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->YaH a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yaq=Some(ValWord(n2w op)) ->Yer a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a -> (forall z,evaluate(before_mark Yr3(Yh(Yax op)),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32) /\ (forall pre,evaluate(YeI op,h)=(None,pre) ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yaw pre)) ->YGp a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(YjSL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;destruct(Prefixes h Hit Eq)as(Watch&Reg).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:forall q pre r,(q=YeI op \/q=before_mark sender_site(YeI op)) ->evaluate(q,h)=(r,pre) ->YaZ r ->YjRY h ev rec pre).
{ intros q pre r Choice Run Flow.
refine(YjSM q start h pre h op ev rec r Op(proj1 M0) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap _ Choice _ Run Flow).
2:{ change(YjRY(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))(conj(fun i _=>eq_refl)eq_refl)). }
intros site f args W Ne Here.
exact(YiVI h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here). }
refine(conj _(conj Watch _)).
- intros site x args p ls rt val z Path Mark Here Enter Body'.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfM _ _ _ _ _ Path)as(y&Exec&EqY).
pose proof(proj1(Inv _ y None(or_intror eq_refl)Exec Logic.I))as Iy.
pose proof(rjbL_data h y x ev rec(eq_sym EqY)Iy)as Ix.
destruct(YiVI h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "get_account")args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate)Here x p ls rt _ z At Ix Enter Body' Logic.I)as(_&K).
unfold Yl;apply K;destruct Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros pre r Run Flow.
destruct(Inv _ pre r(or_introl eq_refl)Run Flow)as(L&Words&Slot);refine(conj L(conj _(conj _ _))).
+intros i I;rewrite(Words i I);exact(f_equal(fun x=>Yl x rec i)Eq).
+intros _;rewrite Slot;exact(f_equal(fun x=>Yl x ev 88)Eq).
+intros ->;exact(Reg pre Run).
Qed.
End Qczh.
Module Qczi.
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
Import QN Qqh QFa QZ Qaj Qao Qaa Qb9 Qbn QJ QG QT QQ Qjy Qaq QbD QBj QsY Qff Qac QeU Qbbs QyJ Qkj Qbc QAe QNz Qak QqB Qcl Qbu QfP QlW QgS QkX.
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
Import Qbc QuQ QBj QZ QT Qaa Qao Qb9 Qfo QVd QDc Qbn QsY QbO1 QKH Qqh QAe QQ Qjy Qff Qac Q3F Qaq QJ QbD QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QcOs QczL QcVa QuQ.
Import Qbo.
Import QczN Qbe5.
Definition YjSO op f:=YiEb op f&&negb(bool_decide(f=strlit "extend_memory")).
Theorem YjSP(start e y o:S)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YcR(YeI op)e(YjRe o ev rec)site f args) ->YjRe o ev rec e ->evaluate(before_mark Yr3(YeI op),e)=(r,y) ->YaZ r ->YjRe o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=YjRe o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(YjRf o x z ev rec E)).
assert(Check:Yjp Yni(effect_function(YjSO op)5)(before_mark Yr3(YeI op))=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(YBB _ e Q T _(Yp0 _ _ Q T(YjSO op)_ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(Live&Log).
pose proof Live as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcP f=true ->rjbL o ev rec z ->Q z).
{ intros Test Post;split;[exact Post|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros;apply Yo;change(dimword 64)with 18446744073709551616;lia. }
assert(K:YmS ev rec(ev+n2w 32)%w).
{ split;[right;rewrite Off by lia;lia|].
intros i I Bad;apply(f_equal w2n)in Bad;rewrite !Off in Bad by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Apart:YuS x ev(ev+n2w 32)%w).
{ pose proof Sx as((_&_&_&base&sp&cap&fp&top&Lb&_&Lc&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite Lb in Hb;injection Hb as<-;rewrite Lc in Hc;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YDD _ e ev rec(ev+n2w 32)%w _ M Fe Gap K site f args Test Here x p ls rt r0 z At(conj Sx(conj Apart Log))Enter Body Fl))). }
apply Bool.andb_true_iff in B as(B&Ne);apply Bool.negb_true_iff in Ne.
assert(Diff:f<>strlit "extend_memory")by(intro Eq;subst f;discriminate Ne).
destruct(YsJ f)eqn:Base.
2:{ assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ clear -Kind B Base;destruct Kind as[->| ->];change(YFk f=true)in B||change(cc_bnd f=true)in B;unfold YFk,cc_bnd in B;rewrite Base in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- exact(reader_invocation _ e Q(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- exact(reader_invocation _ e Q(strlit "u256_lt")ltac:(vm_compute;reflexivity)T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
- destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' _ args(or_intror(or_introl eq_refl))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' _ args(or_intror(or_intror(conj Op1 eq_refl)))Diff H x p ls rt r0 z R Ix Enter Body Fl).
- split;[exact(YfxU _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Live Enter Body Fl)|].
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
transitivity(Yl x ev 32);[|exact Log].
unfold Yl.
apply(YHG(set_locals ls(dec_clock x))z ev _ YbOU r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;apply(f_equal(@w2n 64))in E.
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);cbn in I;intuition lia. }
clear B;rename Base into B.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Live)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(Step eq_refl(conj Bz0(conj Bz Az))).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ transitivity(Yl x ev 32);[apply Mem;left;rewrite Yo by lia;lia|exact Log]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Live].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(YgX Yr3 _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(site' &R&H).
exact(Writers site' f args(or_introl Wr)Diff H x p ls rt r0 z R Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YjRg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
End Qczi.
Module Qczj.
Import QaU.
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
Import QuQ Qbfw QdA Qb0 QZ QT QdU QaF QcNK Qfo QbE Qah Qpx QQ QbM Qbz Qbd Qac QcNy Qai QJ Qab QcQu QcVP QcVQ QcVY QcP4 QcOt Q6p QcQv QFy QY QaK QN QG Qhv Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcze QczU QcpP QcaZ Qco Q19 QFa QbN BBCopy QuQ Qbo Qbe5.
Import Qaa Qczf QWC Qczg QczL Qczh Qczi QczN QbeC.
Lemma YjSQ input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->Ybh a ev msg ->YbV a msg 152 ->YbV a msg 160 ->Yae a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->YaH a ev rec tail ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->eval a Yaq=Some(ValWord(n2w op)) ->Yer a -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a -> (forall pre,evaluate(YeI op,h)=(None,pre) ->forall final res,evaluate(Yh(Yax op),h)=(res,final) ->Yah res ->Yaw pre)) ->YGp a u ev rec.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy Prefixes.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
refine(YjSN input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fetch Copy _).
intros h Hit Eq;split;[|exact(Prefixes h Hit Eq)].
intros z Run.
assert(Cut:before_mark Yr3(YeI op)=before_mark Yr3(Yh(Yax op)))by(apply Ygdn;destruct Op as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Run.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Inv:YjRe h ev rec z).
{ refine(YjSP start h z h op ev rec None Op(proj1 M0) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap _ _ Run Logic.I).
2:{ change(YjRe(Yj h)ev rec(Yj h));rewrite Eq.
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))eq_refl). }
intros site f args W Ne Here x p ls rt rv y At(I&Len)Enter Eval Good.
destruct(YiVI h input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne Here x p ls rt rv y At I Enter Eval Good)as(Post&Keep).
split;[exact Post|];transitivity(Yl x ev 32);[|exact Len].
unfold Yl;apply Keep;destruct Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Inv as(((St&_) &_) &Len);exact(conj(proj1(proj1 St))Len).
Qed.
End Qczj.
Module Qczk.
Import QcbV QcbW QcbX QcZf Qrt QqA Qig QdA QJD Qas QdU QaF QbN QbE Qah QaE Qpx QQ Qbz Qai QJ QlH QcbY Qlq QJR Qf1 Qvv QeC QN QG Qaw Qya Qd3 QcZc QkO Qlr QcB QaC Qdv QbU.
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
Import QaC QdA Qas QT QdU Qan QaF Qao QbE Qah QaE Qfs QdH QQ QbM Qai QJ Qab Qf1 Qvv QeC QN SiteTracker QG Qay QaT Qco.
Import QlH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcaX Qlf.
Import Qcza Qczj QcpP BBCopy.
Theorem YjSR op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yae s ev ->YcC bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YfZ bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykq s bs tx msg fence first ev ->Ytc s msg ->Ys2 s bs tx msg fence first ->YbF s log ->YfJ s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbE u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=Yfw dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor ->Yf5 chosen s ->Yfw dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->YgO start Yz s ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->G s ->Yer s ->YGp s t ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl Reg Copy.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(Yyz s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YvQ start s lower M(Qaw.Yac _ _ _ D)U Pair Site ltac:(lia))as Arena.
refine(YjSQ input ctxt s0 k lower s t op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U Pair Site Run Time Kind Nest X Arena Lay Child W1 W2 Buf(proj1 L)Target Chain(proj1 Journal)Fetch Copy _).
intros h At E pre Exec z r Body Flow.
exact(YjSD op input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet stop owns chosen D Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal Lay Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow(Yur bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s h E Reg)pre Exec).
Qed.
End Qczk.
Module Qczl.
Import Qcb5 QcVO QcVM Q6J QhM Qqq Qf1 QlH QccX Qki QdA Qcch QbE Qf7 Qa9.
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
Import HostMemory.
Import QfJ Qas Qdv QbW QdU QaF FrameIterationWork Qa4 QbN QaG QaR QaH Qbz Qiv Qo9 QJ Qab Qaj Qccp Qlr QhQ Qha Qlq QcB QN Qau QG Qa3.
Import Qay.
Import BBCopy QbE.
Import Qccr QlH Qf1 Qpy QdA Qki Qja QjB QaC Qud QQ Qao QqI Qccx Qya Qd3 Qan QkO QqG Qccw Qai QbU Qcb4 Qig Qrr QoV Qq8 QoQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qdv Qan QaF FrameIterationWork Qa4 QaG QaR QQ QaH Qai QJ Qaj QqQ Qok Qlr Qnt QhQ Qha QiW QoF Qrb Qp1 Qja QjB QcB QN QG Qa3 Qay.
Import Qqn QpH Qoo QcO QfY Qq3 Qou Qhn Qbq QT QnY QoI Qo1 Qrz Qjw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qccu QqF Qcb4 Qud QG Qao Qay Qab QcF.
Import SourceSemantics.
Import Qccy Qe0 QbN QbW QwE Qcb3 QcUW QcRs Qpy Qlq QoF QpV QdU Qbz QlH QcPU.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qczk QcpP Qccz BBCopy QcZc Qud QfJ.
Theorem funds_entry input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YgO start Yz a ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbX bs tx log bo arr floor -> (forall p len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Qbq.driver_prefix head pre ->Yan Yar pre=true ->lower+1<=clock pre ->Yj a=Yj pre -> (w2n op=241 \/w2n op=242) ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->forall G:S->Prop,ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->G pre ->YbE pre bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yer a ->forall ev0 rec0,YaC pre ev0 rec0 ->YGp a b ev0 rec0.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Base Room Prefix On Cut Eq Paid Fetch E Time G(Heads&Storage&Query&sel&ReadSel&Clear&Pick)Pre Reg Copy ev0 rec0 Ex0.
pose proof Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&Order0) & (Targets&_) &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaC a ev rec)by(change(YaC(Yj a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables&Sponge&Bl&End&Warm&Core&Caller&Jname&Jcap).
pose proof Warm as(e&r&aa&ak&_&_&_&Links).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1 Reg)as Rt.
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Fresh].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu3 head pre bs tx msg fence first ev owns Query Rt(Yu4 head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(YcS pre ev rec X)as Small.
pose proof(proj2(Yg6 start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaH a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhF pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Gap:w2n(YD bs)+64<=w2n log).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&Bs&Ts&_).
exact(Ywt input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit). }
assert(Order:Yal bs tx).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&_).
split;[apply YlI|];lia. }
pose proof(proj1 Ex0)as(E0&C0&_).
unfold YF in E0,Ev;rewrite Ev in E0;injection E0 as<-.
rewrite Cur in C0;injection C0 as<-.
exact(YjSR(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop owns sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(YfA bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (YzG pre a msg Eq Pack)(YCa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles))Base Pick Room Bounds(YiZ4 sel pre a Eq Clear) (YoC _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl(Yur bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns pre a Eq(conj Reg(Ycc a pre(eq_sym Eq)Caller)))Copy).
Qed.
End Qczl.
Module Qczm.
Import QY.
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
Import QN Qai QG QcO Qj3 QJ QaH QjS QeQ Qbq QaR Qa4 Qas QdA QiW Qpj Qi8 QcB Qco Qb5 Qac QQ Qah Qig QqF QqG QqI QqR Qr4 QbS Qha QrS QuA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import Qczl QcpP Qcg2 Qab QaF QbW BBCopy.
Theorem YjSS input ctxt s0 k lower(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let c:=lower+1 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start c ->Yra start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmL s ->Yrc s c ->forall x,Qbq.driver_prefix s x ->Yan Yar x=true ->c+1<=clock x ->forall a b(op:word 8),reached driver s Yz a ->Yj a=Yj x -> (w2n op=241 \/w2n op=242) ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yer a ->forall ev rec,YaC x ev rec ->YGp a b ev rec.
Proof.
intros D start c U0 P0 Seeds Heads At Low Open Meter.
destruct(Ycm _ _ _ U0 P0)as(U&P).
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
assert(Balance:YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQY input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(YVz s(c) (fun s:state 64 HostMemory.HostMemory=>(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw s) /\Ycr s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(YFt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0(YFv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YFu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D(conj Code(YQ _ _ _ D))At U P(YFs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(YioF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior&Dispatch&Inputs&Restore).
destruct(Ycm _ _ _ U P)as(Uz&Pz).
assert(Keep:forall x,Qbq.driver_prefix s x ->Yan Yar x=true ->c+1<=clock x ->live_history(fun x:state 64 HostMemory.HostMemory=>(YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycr x)s x/\(fun x:state 64 HostMemory.HostMemory=>(YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycr x)x).
{ intros x0 Px Ox Tx.
refine(Yj1j bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Ymu _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Ymu _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Ymu _ _ _ _ O)La ep Epi ltac:(lia)). }
intros x Pre On Time a b op Here Eq Kind Fetch E LowB Copy ev rec Ex.
destruct(Keep x Pre On Time)as(Hist&Live).
destruct(Prior x Hist On ltac:(lia))as((Bank&Pack&Target&Journal) &Store&_&Read).
destruct Under as(out&InitOut&In).
refine(funds_entry input ctxt s0 k lower s x a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op D(conj Code(YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ At Here)U0 P0(ex_intro _ out(conj InitOut(reached_trans _ _ _ _ _ _ In Here)))Nib H2 H3 H8 SubR H17 Pre On ltac:(lia)Eq Kind Fetch E LowB(fun _=>True)_ Logic.I(proj1(proj1 Live))Copy ev rec Ex).
exact(conj(conj Bank(conj Pack(conj Target(fun Pr _=>Journal Pr Live))))(conj Store(conj H11 Read))).
Qed.
End Qczm.
Module Qczn.
Import QY Qab Qac.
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
Import QN QJ QG QaH Qbq QaR Qa4 FrameIterationWork Qcot QjS QcI Qti QbT Qam QaF Qab Qcow Ql9 Qcp9 Qar BBCopy QaG QkE QcpB Qaz Qap Qcp Qkr Qb5 QCW QbN Qbz QbW QbE Qkg QpO QcpP Qai.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Import QczZ Qczm QcO Qj3 Qkc Qb6 QlQ QaJ QbS QuA Qcm Qah QQ.
Definition YjST(start:St)cut:=forall head x y,reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->YX3 x ->~YmL head ->YbZ start x ->Yj3s start head(cut+1+1) ->forall pc u(b:word 8),let site:=Ybj(YaX(dec_clock x))pc in eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz site ->eval site Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,site)=(None,u) ->Yj y=Yj u ->Yj4I(w2n b)=false ->Yq0(w2n b)=false -> ~Yj5W b ->w2n b<>64 ->YZ site ->Yer site -> (forall ev,YF site ev ->YMh(memory site)ev=true) ->List.In(w2n b)Yj5c ->~(160<=w2n b<=164) ->w2n b<>93 ->w2n b<>71 ->cut+1<=clock u ->~(w2n b=49 \/w2n b=63 \/w2n b=59) ->w2n b<>60 ->w2n b<>84 ->forall j,source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Yfd site b ->Yr0(dec_clock x)y j ->List.In(w2n b)[240;245] ->forall ev rec tail root stack,YaH x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaC x ev rec ->Yae x ev -> (qbb site ev rec u \/YWP start site site u ev rec tail cut) ->YGp site u ev rec.
Theorem YjSU input ctxt s0 k cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start(cut+1) ->Yra start(cut+1) ->YqR start(cut+1) ->YjST start cut ->Yj6G start cut.
Proof.
intros D start U P Seeds Heads Meter Rest.
apply(YjSC input ctxt s0 k cut D U P).
intros head x y H Pre On Run Ony Time Old Open Bank Live pc u b site Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After Kind ev rec tail root stack Chain Nest Ex Bf Result.
destruct(classic(w2n b=241 \/w2n b=242))as[Paid|OtherOp].
2:{ refine(Rest head x y H Pre On Run Ony Time Old Open Bank Live pc u b Pc Site Fetch Call End Mark Ext Other Other64 Arena Copy Store W OtherLog Other93 Other71 Tu NotAcc Other60 Other84 j Work Go Out No After _ ev rec tail root stack Chain Nest Ex Bf Result).
cbn[List.In]in Kind|-*;intuition. }
pose proof(Qcm.Ycl head x Pre)as At.
pose proof(Yay _ _ _ _ At)as Bs;change(clock x<=clock head)in Bs.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D):mapped start)as M.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H At))as Mx.
destruct(Yfe x On)as(w&G&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(Ykn _ _(dec_clock x)y j pc(proj1 Mx)Iter Run Work Go Pc)as LocalSite.
destruct(Ycm _ _ _ U P)as(U1&P1).
pose proof(Y57 input ctxt s0 k(cut+1)D U1 P1 Seeds Heads Meter head H ltac:(lia)Open)as Past.
exact(YjSS input ctxt s0 k cut head D U P Seeds Heads H ltac:(lia)Open Past x Pre On ltac:(lia)site u b LocalSite eq_refl Paid Fetch Call ltac:(lia)Copy ev rec Ex).
Qed.
End Qczn.
Module Qczo.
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
Import QjI Qbw QW6 QUx QgL QSS Qbe9 QbgF QdA Qkp QZ QT Qky QcLx Q2E QDt QcN8 QcMc QcMW Q8q QcMX Q5Y QlD Qcl QaF Qaa Qao QQM QEK QaG Qsr QsF QQ QbM Qac QxL QTM QSp QXn Qai Qbm QJ Qab Q9G QcOX Qbu QY QN QG Qbs Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbdS QcOY.
Definition YjSV(s:S)ev:=YF s ev/\ (exists ptr,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord ptr) /\w2n ptr<=w2n ev) /\ Yl s ev 216=panSem.Word(n2w 0).
Theorem YjSW input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YK3 a h ev bs tx msg fence first ->reached YbU h Yhs w ->YjSV w ev.
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(Ygim h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8e h x ev Fr Clear)as Outer.
destruct(YC4 h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFM ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymo bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHx true x tx addr).
{ destruct(Yxg bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygr x bs tx addr(proj2(proj2 Ix))(Yi5s x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
split.
{ unfold YF;rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Yt1 c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev. }
split.
{ exists sp;split;[|exact Le].
rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body). }
unfold Yl;rewrite(f_equal memory Frame:memory w=memory z).
change(Yl z ev 216=panSem.Word(n2w 0)).
destruct Clear as(G&_&_&Keep).
transitivity(Yl x ev 216).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 216)%w=w2n ev+216)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YKd input ctxt s0 k c z rv(ev+n2w 216)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- exact(Ygbr h x ev(proj1 M)Ev Emp Path).
Qed.
Import QcR9 Qad.
Lemma YjSX msg(a s t:S)ev:mapped s ->YiE0 msg a s ev ->evaluate(YuG,s)=(None,t) ->YjSV s ev ->YjSV t ev.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y9S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi59 s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycn s ev 168 M Fr ltac:(lia)eq_refl)(Ybt s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
intros(_& (q&H&Bound) &Z).
rewrite Sp in H;injection H as<-.
split.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- split.
+exists sp;split;[|exact Bound]. rewrite(f_equal globals Exit:globals t=globals fin), (YYo en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
+rewrite<-Z;unfold Yl;apply(proj2(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)).
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qczo.
Module Qczp.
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
Import QcLM Qbw QbcC QFV QUx QgL QGM QdA Qb3 QT QcLb Qky QcMf QcN6 QcN3 QcMb QcMk Qb3b QaF Qaa Qao QaG Qsr QQ QbM Qbd Qac QxL QXn Qai QJ Q9G QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Import Qczo QcR8 QcRJ QcOX Qaa QZ.
Lemma YjSY msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDv msg d s ->QJ.entry_call s(strlit "is_account_alive")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->forall parent,YjSV s parent ->YjSV z parent.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4w input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
intros parent(E& (ptr&KeyPtr&Limit) &Zero).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
rewrite Sp in KeyPtr;injection KeyPtr as<-.
split.
{ unfold YF;rewrite(Y8a en z _(proj1 M)Run _(or_introl eq_refl));exact Ev. }
split;[exists sp;exact(conj(Scratch sp Sp)Limit)|].
destruct(YiKi(fun _ _=>True)input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca sp D At U P Time Floor(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)Addr(Yci s en bs tx msg fence first ca(Ya4 s en _ _ _ _ _ eq_refl)Created)Sp Low Run)as(_&High).
rewrite<-Zero;unfold Yl;apply High.
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YjSZ msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDv msg d s ->QJ.entry_call s(strlit "account_deployable")QUx.Yo3 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->forall parent,YjSV s parent ->Yl z parent 216=panSem.Word(n2w 0).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUx.Yo3 extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya4 s en bs tx msg fence first eq_refl)as Enter.
intros parent(E& (ptr&KeyPtr&Limit) &Zero).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
rewrite Sp in KeyPtr;injection KeyPtr as<-.
destruct(YiL1(fun _ _=>True)input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Yci s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(_&High).
rewrite<-Zero;unfold Yl;apply High.
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YjSa msg parent input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbU en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->YiDv msg a s) -> (forall w s,reached YbU en Yhs w ->evaluate(YuG,w)=(None,s) ->YjSV s parent) ->Yl t parent 216=panSem.Word(n2w 0).
Proof.
intros D start U P Site Rd Run Low M At Arms Ready Keep.
destruct(Yi90 en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgYV,YgYZ in E,Path.
destruct(Qb3b.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3x _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDx msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
assert(Clear:YjSV q parent)by exact(YjSY msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia)parent(Keep _ _ Enter Warm)).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_& (_&Roof&_) &Active&_).
destruct(Yi9E ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDw msg a q x ev Post Active Gas Names)as X.
unfold YHi in PathX,Reach.
destruct(Ye3x _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3b.YUx _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
refine(YjSZ msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)parent _).
destruct Clear as(EP& (ptr&Key&Bound) &Z).
unfold YF in EP,Active;rewrite Active in EP;injection EP as<-.
destruct Gas as(G&_&_&Words).
split;[unfold YF;rewrite G;exact Active|].
split;[exists ptr;rewrite G;auto|].
rewrite<-Z;unfold Yl;apply Words;intros i H Eq;apply(f_equal(@w2n 64))in Eq.
change(w2n ev+280<=2965299200)in Roof.
destruct H as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qczp.
Module Qczq.
Import Qky QB4.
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
Import QXM QZ QU QVm QaF Qao QFI QaU QRN Qbn Qte Qqh QQ Qbd Qac Qai QJ Qab Qsc QN QG Qkj Qp7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Import QcpP Qczc QczU QcON Qbbs QaG QFa.
Definition YjSb d(e:S)ev rec:=forall en mid result,reached(YfG d)e YbU en ->evaluate(YbU,en)=(result,mid) ->Yah result ->retained e mid rec/\ (result=Some(panSem.Return(ValWord(n2w 1))) ->YGp e mid ev rec).
Theorem YjSc input ctxt s0 k lower(a u e t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfG d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YJS d e ev rec ->evaluate(YfG d,e)=(r,t) ->Yah r -> (forall pre rr,evaluate(creation_prefix d,e)=(rr,pre) ->YaZ rr ->record_words e pre rec) ->YjSb d e ev rec ->YGp e t ev rec/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YjS2 e t ev rec).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow Prefix Step.
assert(Local:retained e t rec ->(forall v,r=Some(panSem.Return v) ->YF t ev) ->YGp e t ev rec/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YjS2 e t ev rec)).
{ intros Words Live.
destruct(YiDf input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low Me Fe Gap Ctx Run Flow)as[(((( (Act&Cur&Empty&_) &_) &_) &_) &_)|((val&Eq) &_)].
- split;[split;[exact Words|intros Bad;exfalso;exact(Bad Act)]|].
intros;exact(conj Act(conj Cur(conj Empty Words))).
- split;[split;[exact Words|intros Bad;exfalso;exact(Bad(Live val Eq))]|].
intros ex H;congruence. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRy e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ apply Local.
- intros i I;apply(Prefix t _ Early eq_refl);lia.
- intros v _;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as(((St&_) &_) &_);exact(proj1(proj1 St)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- apply Local;[|intros v H;discriminate H].
intros i I;unfold Yl;rewrite(f_equal memory Back:memory t=memory mid).
exact(proj1(Step en mid _ At Throw eq_refl)i I).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVm.frame_set_var mid _ val _).
destruct(Step en mid _ At Call Logic.I)as(Words&Pub).
destruct(YiDY input ctxt s0 k lower a u e en mid d ev rec _ D U P Site Handler At Body Low Me Fe Gap Ctx Call Logic.I)as[(B&_)|(Eq&_)].
+pose proof(YhJ e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
apply Local.
*intros i I;assert(Small:i<=96)by lia.
unfold Yl;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YgXH _ post w ev rec 1 _ started_tail_checked Mp Fe Gap(proj1 Bp)Tail Go(rec+n2w i)%w(or_introl(ex_intro _ i(conj Small eq_refl)))).
rewrite(f_equal memory F:memory post=memory mid);exact(Words i I).
*intros v _;change(YF(Yj t)ev);rewrite Back.
exact(proj1(proj1(proj1(YOC post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)))).
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R post w _ Hs Tail)as(ret& ->).
assert(Final:Yj t=Yj mid).
{ rewrite Back,(QFI.started_skip post w ret Hs Tail);exact F. }
split;[change(YGp e(Yj t)ev rec);rewrite Final;exact(Pub eq_refl)|].
intros ex H;discriminate H.
Qed.
End Qczq.
Module Qczr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q6p QB4 QXM QdA QFa QT QdU QaF Qfo QbE Qah QaU Qpx QaM QQ Qbz Qac Qai QJ Qab QcR3 QcON Qsc QcQu QeC QN QG Qp7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qczq QczU QcpP QbM Qah QQ QG.
Lemma YjSd root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yae a ev ->YfJ a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec) -> (forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfG d)e ->Yj e=Yj a ->YJS d e ev rec ->evaluate(YfG d,e)=(r,t) ->Yah r ->YjSb d e ev rec) ->eval a Yaq=Some(ValWord(n2w op)) ->YGp a u ev rec.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After Fetch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
refine(YjS4 op a u ev rec lower _ Fetch M Fr Gap _ Body Low).
{ destruct Op as[->| ->];cbn[List.In];tauto. }
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfG d)by(rewrite Kind;destruct d;reflexivity).
unfold YjS3;rewrite Decl.
assert(Exit:forall e t r,reached Yz a(YfG d)e ->Yj e=Yj a ->evaluate(YfG d,e)=(r,t) ->Yah r ->YGp a t ev rec/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YjS2 a t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
pose proof(YiKT root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain)as Prefix.
pose proof(YjSc input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low(path_mapped _ _ _ _ M At)Fr Gap ContextE Run Flow(fun pre rr E Fl=>proj1(proj2(proj2(Prefix pre rr E Fl))))(After d e t r Kind At Eq ContextE Run Flow))as Result.
change(YGp(Yj a)t ev rec/\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->YjS2(Yj a)t ev rec)).
rewrite<-Eq;exact Result. }
split.
- intros h y v At Eq Run _;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run _;exact(proj2(Exit h y _ At Eq Run eq_refl)ex eq_refl).
Qed.
End Qczr.
Module Qczs.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFV QgL QJn Qyp QKp QGM Qy3 QdA Qb3 QZ QT QU Qky QIV QD4 QAO QIQ QKZ Qxy QbW QaF Qaa Qao QaG Qah QQ QbM Qac QxL Qai QJ Qab QzS QY QN Qkl QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q9G QDt Qaa.
Theorem YjSe(s w a stop:S)ev rec ca sender v:mapped s ->reached Yc4 s Yit w ->reached Yc4 s(nonce_tail false)a ->evaluate(nonce_tail false,a)=(v,stop) ->Yq7 v ->YH ev ->YaC s ev rec ->Y1i s a ->Yl a ev 216=Yl s ev 216 ->Ya a(strlit "contract_address")ca ->Ya a(strlit "sender_address")sender ->Yl w ev 216=Yl s ev 216/\ (forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros M Sc Path Run Flow Fr Stack Keys Old Ca Sender.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
unfold YF in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(YggF a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Yggf x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)ltac:(rewrite G;exact Sa)ltac:(rewrite G;exact Fa)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(Yi9a s w site(proj1 M)Sc Site)as ->.
destruct(Yfq s ev rec Stack)as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
split.
- rewrite<-Old;unfold Yl;apply Outside;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros ptr H;unfold Ya in H,Ms;rewrite Ms in H;injection H as<-;exact Cap.
Qed.
Theorem YjSf msg input ctxt s0 k lower(d u s w last:S)ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yc4 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YI8 s ev msg ->YaC s ev rec ->reached Yc4 s Yit w ->evaluate(Yc4,s)=(v,last) ->Yq7 v ->w2n rec+104<=w2n ev ->Yl w ev 216=Yl s ev 216/\ (forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
destruct(Yi9e s last ev _ M(proj1(proj1 Stack))Flow Run)as(x&y&Path&Gas&Names&Body).
destruct(YiAx s x ev msg I Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Fr&Act&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(Ygfy x y false sender _ Mx Addr Flow Body)as(en&fin&rv&after&Site&Init&Arg&Nonce&Out&Loc&Next&Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(YoH x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:Yct bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yci x en _ _ _ _ _ _(Ya4 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
intro Gap.
destruct(Yfq s ev rec Stack)as(sp&Sp&_&Cap).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
pose proof(proj2(Yi46 input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Root Visit U P Me Te Arg Read Je Spe Floor Nonce ltac:(lia)))as High.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(YjSe s w after _ ev rec ca sender v M Sc Pa Tail Flow Fr Stack _ _ _ _).
- intros name H;rewrite(f_equal globals Out:globals after=globals fin), (Yi4K en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- destruct Fr as(FloorE&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 216)%w=w2n ev+216)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold Yl;rewrite(f_equal memory Out:memory after=memory fin),High by lia.
rewrite(f_equal memory Init:memory en=memory x).
apply(proj2(proj2(proj2 Gas)));intros i H Eq;apply(f_equal(@w2n 64))in Eq.
destruct H as[<-|[<-|[<-|[]]]];rewrite Off,Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold Ya;rewrite Loc;exact Ca.
- unfold Ya;rewrite Loc;exact Addr.
Qed.
Import QgL Qyp QU Qky Q2E Qxy QbW QkJ QaF QaG QQ Qac Qai QJ Q9G QcOX QzS QcOY QY QN QG.
Theorem YjSg input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbU en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YK3 a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Ycj en bs tx msg fence first ca ->Yky en msg 152 ->reached YbU en Yc4 h ->YaC h ev rec ->reached Yc4 h Yit w ->evaluate(Yc4,h)=(r,t) ->Yq7 r ->Yl w ev 216=Yl h ev 216/\ (forall ptr,Ya w(strlit "child_mark")ptr ->w2n ptr<=w2n rec).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached YbU en Yhs w ->YiE0 msg a w ev).
{ intros w0 At;exact(proj2(YiE2 input ctxt s0 k lower a u en w0 ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbU en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YI8 h child msg).
{ intros branch h0 At Kind;refine(YiDz msg input ctxt s0 k lower a u en h0 branch D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiE1 msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YjSf msg input ctxt s0 k lower a u h w t ev rec r D U P Site(reached_trans _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow Gap).
Qed.
End Qczs.
Module Qczt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfP QlV Qhh QT QU QD4 QcLZ Qxy QbW QcOP QCA QxG QzQ QJ Qab Qbk QY QN QF9 QcN0 QdA QgL Qb3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjSh(s t:S)ev rec:code s=Yi ->Yi9j s ->YaC s ev rec ->evaluate(Yit,s)=(None,t) ->exists msg en z caller last rv,Ya caller(strlit "out_start")(n2w 0) /\Ya caller(strlit "out_size")(n2w 0) /\(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\ Yi9j en/\Ya en(strlit "kind")(n2w 2) /\ (forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\ reached Yit s YgM en/\Yj en=Yj s/\ evaluate(YgM,en)=(None,z) /\caller=z/\ reached Yit s Yfj caller/\YY5 caller ev rec msg(n2w 2) /\ evaluate(Yfj,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\YiW caller(strlit "csnap"::YfT).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Ydi s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached Yit s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6l s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QbfP.create_args=Some vs)in A.
cbn[QbfP.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YY5 entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiDh entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:YiW caller(strlit "csnap"::YfT)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YiP entry),z,caller,last,rv.
split;[unfold Ya;rewrite Names by(right;cbn;tauto);reflexivity|].
split;[unfold Ya;rewrite Names by(right;cbn;tauto);reflexivity|].
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(YoH s(YiP entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yci s(YiP entry)_ _ _ _ _ _(Ya4 s(YiP entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End Qczt.
