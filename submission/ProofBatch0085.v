From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0058 ProofBatch0063 ProofBatch0067 ProofBatch0066 ProofBatch0081 ProofBatch0032 ProofBatch0026 ProofBatch0045 ProofBatch0039 ProofBatch0034 ProofBatch0001 ProofBatch0041 ProofBatch0005 ProofBatch0043 ProofBatch0040 ProofBatch0082 ProofBatch0010 ProofBatch0084 ProofBatch0009 ProofBatch0038 ProofBatch0073 ProofBatch0046 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0080 ProofBatch0078 ProofBatch0061 ProofBatch0070 ProofBatch0029 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0072 ProofBatch0060 ProofBatch0069 ProofBatch0027 ProofBatch0068 ProofBatch0019 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.cakeml.semantics Require ast.
Module QbF6.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qak.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qwf Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq QG.
Import SourceSemantics.
Import QT QN QU QdF Qao Qab QdL.
Import asm.
Import Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qub Qo3.
Import Ql8 Qwi Qgz Qab QT QN QU Qao Qa3 Qoa Qa6 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ.
Open Scope N_scope.
Import QbF2 QbM.
Import FrameIterationWork Qbd Qfo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QC7 Q4B QCl QdF Qbd FrameIterationWork Qfo.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT QRI Qwf.
Import Qbq.
Import QdF QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Qwi QU Qoa Qa6 QaM Qak QG.
Import ProtectedGlobal Qau Qa8.
Import Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ QbF2 QbM Qbd Qfo Qa3.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import Qak QPj QjT Qbq QG Qa4.
Import QaP Qkt.
Import QCl.
Import QBF.
Import QbM QwY Qje QbBu QiS Qjz.
Import QDC.
Import QRI Qwf.
Import FrameIterationWork.
Import QmG QQa.
Import QdF QdL Qmk.
Import QaR QfR Qqm QJ.
Import QU Qao Qa6 QN QT QnJ Q2f QPr QD7 Qa3.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO.
Import QbF2.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXu {F} root(start s z:state 64 F)op ret:op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y01 op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y01 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y01 op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YfXv {F} root(start s z:state 64 F)op exn:op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y01 op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(Y01 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(Y01 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(Y01 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yax op)).
{ assert(Look:lookup_code(code s)(Y01 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yax op),en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
    End QbF6.
Module QFE.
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
Import Parameters SourceSemantics.
Open Scope N_scope.
Import Qau Qa8.
Import QPj QjT Qai Qbq Qa4.
Import Qkt.
Import QBF.
Import QbM QaJ QCf QwY Qje QiS Qjz QdC Quz QFf.
Import QRI.
Import QDb.
Import QbE0 Q4y QbF1 QmG QQa.
Import QdL Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import QbA Qbd QaP Qex QaH FrameIterationWork.
Import Qbs.
Import Qaq.
Import QDC.
Import QeU Qbz QwD QaU.
Import QU2.
Import ProtectedGlobal.
Import Qhz QdU QAt QCS QlD Qi7 Qbn Qhw Qub Qo3 Ql8 Qwi Qgz Qab Qa2 Q3O QNz.
Import QbE Qff QbD Qbb SiteTracker.
Import QFI QeC Qkj.
Import QT QN QU QQ Qao Qa3 Qoa Qa6 Qbo Qaj Ql3 Qbm Qa5 Qak Qac QY Qar Qaa QG QJ.
Import MessageFields.
Import QSE QyV QBj Qjy Qbc QaM Qcx Qb9 QlW QfO QeL QnA QZO QjP QAD QbF2 QsY QDc QRN QVd QcG QaD QbJ Qba Qbj.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YTQ:=match prefix_target Yb5[] (Yh guestFn_op_call)with Some q=>q|None=>panLang.Skip end.
Definition YCR:=match YTQ with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YvO:=match YTQ with Seq(If _ _ b)_=>b|_=>panLang.Skip end.
Definition YfXw:=match YTQ with Seq _ q=>q|_=>panLang.Skip end.
Example call_tail_shape:YfXw=QFI.after_started.
Proof. vm_compute;reflexivity. Qed.
Import QdL QcG Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import QaP Qex QaH Qbs.
Import QDC.
Import QeU Qbz QwD.
Import QU2.
Import Qhz QdU QAt QCS QlD QeL Qi7 Qhw Qub Qo3 Ql8 Qwi Qgz Q3O QNz QaD.
Import QbE QlW Qff QbD Qbb SiteTracker.
Import QFI QeC Qkj.
Import Qoa Qa6 Qbo Ql3 Qa5 Qba Qac Qar Qaa.
Import MessageFields.
Import QSE QfO QjP Qbj QsY QyV QBj Qjy Qbc QaM Qcx.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL Qak QBF QbJ QQ Qcu QsL QU5 QY Qa4 Qab.
Import QaU QbA Qkt.
Import FrameIterationWork Qbd.
Import Qbn Qa9F Qa3 Qb9 Qbm Qao QE6.
Import Qa2 QTA ProtectedGlobal Qa3D Qaj.
Import QDc.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfXx {F} root(start o:state 64 F)rt0 stack ev rec tail l bs tx msg fence first f ps body sh leaves:mapped start ->nested_frames rt0 stack((ev,rec)::tail) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->List.forallb(YbOO(YdB leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(YdB leaves)[64;72;192]body=true ->Yqn body=true -> (forall(x z:state 64 F)r,code x=Yi ->evaluate(body,x)=(r,z) ->globals z=globals x) ->forall site args,YN site f args ->YcR root start(rj_inv o ev rec tail l bs tx msg fence first)site f args.
Proof.
intros M N Fn Calls Glob Slots CW GK site args Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof Ix as(Lx&Cx&Ox);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaL _ _ _ N)as((Fe&_) &_).
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(YHG(set_locals ls(dec_clock x))z ev body leaves r(proj1 Mx)Ev Calls Glob Slots CW Body)as Keep.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory(set_locals ls(dec_clock x))a).
{ intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]]; [rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia]. }
destruct(YfWq x z o rt0 stack ev rec tail l bs tx msg fence first N(GK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)D B Kp Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)).
Qed.
Definition YfXy f:=YcP f||bool_decide(f=strlit "credit_state_gas_refund").
Example call_reject_checked:Yjp YfXj(effect_function YfXy 5)YCR=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfXz {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first r:mapped s ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YCR,s)=(r,t) ->YaZ r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Qs Run Flow.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YV6 o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YfXy f=true ->YN site f args ->YcR YCR s Q site f args).
{ intros site f args Sb Here x p ls rt r0 z At Ix Enter Body Fl.
unfold YfXy in Sb;apply Bool.orb_true_iff in Sb as[Se|Cr].
2:{ apply bool_decide_spec in Cr;subst f.
exact(YfXx _ s o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YfXp(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YfXr site args Here x p ls rt r0 z At Ix Enter Body Fl). }
destruct Ix as(Lx&Cx&Ox).
destruct(YfGy YCR s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(YkT YCR s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
refine(YBB YCR s Q Transfer _(YpZ YCR s Q Transfer YfXy Calls M 5)M YfXj _ YCR call_reject_checked s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfXj in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
- apply YfXh in Rc;subst q.
exact(YfXi x z o root stack ev rec tail l bs tx msg fence first r0 Mx N Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;exact(YfWl x z o root stack ev rec tail l bs tx msg fence first _ _ Sp N Ix Body).
Qed.
Example call_pay_shape:YvO=DecCall(strlit "is")(dc_sh YvO)(strlit "sat_word")(dc_a YvO)(dc_q YvO) /\ dc_q YvO=DecCall(strlit "isz")(dc_sh(dc_q YvO))(strlit "sat_word")(dc_a(dc_q YvO))(dc_q(dc_q YvO)) /\ dc_q(dc_q YvO)=DecCall(strlit "os")(dc_sh(dc_q(dc_q YvO)))(strlit "sat_word")(dc_a(dc_q(dc_q YvO)))(dc_q(dc_q(dc_q YvO))) /\ dc_q(dc_q(dc_q YvO))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q YvO))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q YvO))))(dc_q(dc_q(dc_q(dc_q YvO)))) /\ dc_q(dc_q(dc_q(dc_q YvO)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q YvO))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfY0 {F} root(start u m:state 64 F):code u=Yi ->reached root start YvO u ->evaluate(YvO,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros C R Run.
destruct call_pay_shape as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfXl _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& ->).
rewrite E2 in R1,Run1;destruct(YfXl _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& ->).
rewrite E3 in R2,Run2;destruct(YfXl _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& ->).
rewrite E4 in R3,Run3;destruct(YfXl _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& ->).
rewrite E5 in R4,Run4.
destruct(Ydgz _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply YapC in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
rewrite !YfXa by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Example call_cut:prefix_target Yb5[] (Yh guestFn_op_call)=Some YTQ/\ YTQ=Seq(If YAI YCR YvO)YfXw/\QcG.falls_through(If YAI YCR YvO)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example call_pay_cut:prefix_target gen_mark[]YvO=Some(dc_q(dc_q(dc_q(dc_q YvO)))) /\ evm_error_free(evm_safe_callee 16)(before_mark gen_mark YvO)=true/\arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark YvO)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfY1 {F} root(start u m:state 64 F)err:code u=Yi ->reached root start YvO u ->evaluate(YvO,u)=(Some(Exception evm_tag err),m) ->exists en mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yj m=Yj mid.
Proof.
intros C R Run.
destruct call_pay_cut as(CutG&Safe&RO).
destruct call_pay_shape as(_&_&_&_&E5).
destruct(YEL _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YBb _(Yn2 16)(before_mark gen_mark YvO)Safe u m err C Early). }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YdD _(Yb3 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfXn _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Site),<-(YlT _ _ _ _ R);exact C).
pose proof Entry as(vs&_&Look&_);rewrite Cv in Look;apply YapC in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx v=Yx u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact SF]].
Qed.
Theorem call_op input ctxt s0 k(e t:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->nested_frames root stack((ev,rec)::tail) ->YjY ev rec tail -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yae e ev ->YZ e ->parked_packets e tail ->YfXG start e ev rec tail root stack -> (forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yi5 en ev) -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->Yev entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxF en a) -> (forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YEE u bs tx msg fence first((ev,rec)::tail) ->YEE t' bs tx msg fence first((ev,rec)::tail)) ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->lower<=clock t ->YfXJ(fun _ _=>True)start ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->rj_inv e ev rec tail l bs tx msg fence first t \/Ywj start t bs tx msg fence first.
Proof.
intros D start Root M N Geo Writers Le Ce Bfe Bae Pke Xbe Fits P1 P2 Addr U Pw Cut Prot Run.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct call_cut as(Cut0&Sh&FT).
destruct(Yhc _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
pose proof(YfXt start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfWr e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qba.YbJ _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity|rewrite(Qbj.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaE _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
pose proof(YI _ _ _ _ Run M)as Mt.
assert(Tail_rj:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;pose proof(Yue m last e root stack ev rec tail l bs tx msg fence first QFI.after_started 1 _ started_tail_checked Mm N Im TailRun Logic.I)as Il.
apply(YV6 e last t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)Exit)|exact(f_equal(@be 64 _)Exit)|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last),(f_equal(@globals 64 _)Exit:globals t=globals last);reflexivity. }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail_rj(YfXz u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
- destruct(YfY0 _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfWr e u en root stack ev rec tail l bs tx msg fence first N MGen); [rewrite(Qba.YbJ _ _ _ _ Inner),(Qba.YbJ _ _ _ _ Site);reflexivity|rewrite(Qbj.reached_byte_order _ _ _ _ Inner),(Qbj.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
pose proof Ien as((Len&Cen&Oen) &_&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as At.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QFI.started_skip m last ret Hs TailRun)as Lm.
assert(Ft:Yj t=Yj mid)by(rewrite Exit,Lm;exact SFm).
pose proof(Ya8 _ _ _ _ _ _ _ _ Inner Run Call)as Tm.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:forall a,w2n ev+280<=w2n a ->memory en a=memory e a).
{ intros a A;apply Oen;split;[right;exact A|intro E;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia]. }
pose proof Le as(_& (_&Tl&_) &_).
pose proof(YfR9 e en root stack ev rec tail N Tl Pke High)as Pken.
destruct Xbe as(_&_&Sp&La&Pb).
destruct(YXf start e en root stack ev rec tail N Sp La(Yay _ _ _ _ Inner)Oen)as(Spn&Lan).
assert(Xbn:YfXG start en ev rec tail root stack).
{ split;[exact(proj1 Len)|split;[exact N|split;[exact Spn|split;[exact Lan|]]]].
rewrite(YfE3 e en root stack ev rec tail N High);exact Pb. }
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D At(or_introl eq_refl))as(empty&Empty).
exact(YfXR input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first lower empty D At Geo N Ien Pken Call Ft Mt Tm P1 P2 Addr U Pw Cut Empty(Fits en Inner)Xbn Prot).
+left.
destruct(YfWp en mid root stack ev rec tail l bs tx msg fence first flag Men N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
apply Tail_rj.
apply(YV6 e mid m root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SFm)|exact(f_equal(@be 64 _)SFm)|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),(f_equal(@globals 64 _)SFm:globals m=globals mid);reflexivity.
Qed.
Theorem YfY2 {F}(start e t:state 64 F)root stack ev rec tail l bs tx msg fence first exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->nested_frames root stack((ev,rec)::tail) -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->xinv ev rec tail l e ->Ycx e bs tx msg fence first((ev,rec)::tail) ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->rj_inv e ev rec tail l bs tx msg fence first t.
Proof.
intros Cs Root M N Writers Le Ce Bfe Bae Run.
destruct call_cut as(Cut0&Sh&FT).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
destruct(YEL _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ exact(proj1(YfXt start e t e root stack ev rec tail l bs tx msg fence first _ Cs Root M N Writers Ie Early eq_refl)). }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfXt start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfWr e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data)); [rewrite(Qba.YbJ _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity|rewrite(Qbj.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
assert(ToT:forall x,Yj last=Yj x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intros x SF Ix;assert(SF':Yj t=Yj x)by(rewrite Exit;exact SF).
apply(YV6 e x t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF')|exact(f_equal(@be 64 _)SF')|exact Ix].
unfold Yx;rewrite(f_equal(@memory 64 _)SF':memory t=memory x),(f_equal(@globals 64 _)SF':globals t=globals x);reflexivity. }
assert(ToM:forall x y,Yj y=Yj x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first y).
{ intros x y SF Ix.
apply(YV6 e x y root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF)|exact(f_equal(@be 64 _)SF)|exact Ix].
unfold Yx;rewrite(f_equal(@memory 64 _)SF:memory y=memory x),(f_equal(@globals 64 _)SF:globals y=globals x);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjb e ev rec tail l bs tx msg fence first x ->child_arena x rec).
{ intros x((Lx&_) &_&Ar).
pose proof Lx as(Sx&_).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Gen:forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yx en=Yx u ->rjb e ev rec tail l bs tx msg fence first en).
{ intros en Inner MGen.
apply(YfWr e u en root stack ev rec tail l bs tx msg fence first N MGen); [rewrite(Qba.YbJ _ _ _ _ Inner),(Qba.YbJ _ _ _ _ Site);reflexivity|rewrite(Qbj.reached_byte_order _ _ _ _ Inner),(Qbj.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;apply(ToT last eq_refl).
exact(Yue m last e root stack ev rec tail l bs tx msg fence first QFI.after_started 1 _ started_tail_checked Mm N Im TailRun eq_refl). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(YfXz u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
+destruct(YfY0 _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y4N m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as((Len&Cen&Oen) &_).
destruct(YfWp en mid root stack ev rec tail l bs tx msg fence first flag(path_mapped _ _ _ _ M Inner)N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
exact(Tail(ToM mid m SFm Im)).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAI)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(ToT last eq_refl(YfXz u last e root stack ev rec tail l bs tx msg fence first _ Mu N(proj1 Iu)IfThrow eq_refl)).
+destruct(YfY1 _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as(_&_&Aen).
exact(ToT mid SF(YfX0 en mid e root stack ev rec tail l bs tx msg fence first exn(path_mapped _ _ _ _ M Inner)N Aen(Ca en Ien)(proj1 Ien)GT)).
Qed.
End QFE.
Module QbF7.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qbd QaP Qao QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qam QbD Qaq QaU Qac Qaj.
Import Qkj Qbm QbT QDC Qkt QPj QjT Qaw QaR Qb6 Qa4 QRI QaF Qap Qa6 Qwi.
Import Qbb.
Import FrameIterationWork Qcp.
Import QhM QAt Qbz QdU QbE0 Qgz Qar QbN Qa3 Qub Qbq Qci Qai QG QY Qah QQ Qaz QC0 QeC Qo9.
Import SourceSemantics.
Import QT QN QU Qam Qao Qab QdL.
Import asm.
Import Qmk.
Import QaR Qap Qaz QfR Qqm QJ.
Import Qbb Qam QU Qao Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 QbN.
Import Qbz QwD QaU QaG.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QdS QdU QAt.
Import Qb9 QlD QeL QbD Qi7 SiteTracker Qub Qo3.
Import QbE Ql8 Qwi QaF QgH Qo9 Qgz Qab QeC Qap Qaz QT QN Qam QU QQ Qao Qa3 Qoa Qa6 QaM Qbo Qaj Qbm Qac QY Qar Qah QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import QbE Qab Qaj Qbz Qao QwY Qje QwD QiS Qjz QdC QaU QN QT QJ QaG QY Qac Qaq Qo9 QeC QQ.
Open Scope N_scope.
Import QbF2 QsY Q4y QgH QaF QlQ Qbm QbM QaJ QC0.
Import QbT FrameIterationWork Qbd Qfo.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbF4 QgH.
Import QU QJ QT QN QQ Qab Qbd QaF FrameIterationWork Qfo QY QbT.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT Qaw QRI.
Import QhM Qbq Qai.
Import QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QdS QAt QlD QeL Qi7 Qub Qo3 Qwi Qam QU Qoa Qa6 QaM Qbo Qah QG.
Import ProtectedGlobal Qau Qa8.
Import Qaj Qbz Qao QwY Qje QwD QiS Qjz QdC QaU QN QT QJ QaG QY Qac Qaq Qo9 QeC QQ QbF2 QsY Q4y QgH QbM QaJ QC0 QbT Qbd Qfo Qjy QbD Qb9 QCf Qa3 QbN QaF Qap Qaz Qb6 Qbm Qcp Qos.
Import FrameIterationWork QdU.
Import Qfs Qvt QbE0 Qgz QlQ Qa4 Q9c Q0J QbE Qar Qci Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import QbT QPj QjT Qci Qai Qbq QG Qaw Qah Qb6 Qa4.
Import QaP Qkt.
Import QBF.
Import QbM QaJ QCf QwY Qje QiS Qjz QdC Qaq.
Import QDC.
Import QRI.
Import FrameIterationWork Qcp.
Import QhM.
Import QbE0 Q4y QmG QQa.
Import QC0 QdL Qmk.
Import QaR Qap QfR Qqm QJ.
Import Qam QU Qao Qa6 QN QT QnJ Q2f QPr QD7 QbN Qa3.
Import Qbz QwD QaU.
Import QU2.
Import ProtectedGlobal.
Import Qhz QdU QAt QlD QQ Qi7 Qub Qo3 Qac QY Ql8 Qwi QaF QgH Qo9 Qgz Qab Qaz Qbm.
Import Qar QbE QbD Qbb SiteTracker.
Import QeC Qkj.
Import MessageFields QaG.
Import QdS Qjy QaM Qb9 QeL QZO.
Import QbF2 QsY Qaj QyV Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qbo Qau Qa8.
Import Qex QaH Qbs.
Import QPj QjT Qci Qai Qbq Qaw Qah Qb6.
Import QaP.
Import QbM QaJ QCf QwY Qje QiS Qjz QdC.
Import QDC.
Import QRI.
Import Qcp QhM.
Import QbE0 Q4y QmG QQa.
Import QC0 QdL Qmk.
Import QaR Qap QfR Qqm.
Import Qa6 QnJ Q2f QPr QD7.
Import Qbz QwD.
Import QU2.
Import Qhz QdU QAt QlD Qi7 Qub Qo3 Qac Ql8 Qwi QgH Qo9 Qgz Qaz.
Import Qar QbE QbD Qbb SiteTracker.
Import QeC Qkj.
Import MessageFields QaG.
Import QdS QyV Qjy QaM QeL QZO QbF2 QsY.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL QBF QQ Qcu QsL QU5 QY Qa4 QbT Qab.
Import QaU Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qfo Qa3 Qb9 Qbm Qao Qam QE6.
Import ProtectedGlobal Qa3D Qaj QbN.
Import QbF6 QFE.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem call_step input ctxt s0 k lower bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) -> (forall s,reached QG.entry_call start Yb8 s ->mapped s ->Yaz4 s) -> (forall(h:state 64 HostMemory.HostMemory)ev rec tail l,reached QG.entry_call start(Yh guestFn_op_call)h ->forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark Yb5(Yh guestFn_op_call))h(rjb h ev rec tail l bs tx msg fence first)site f args) -> (forall(h:state 64 HostMemory.HostMemory)en ev,reached QG.entry_call start(Yh guestFn_op_call)h ->YF h ev ->reached(Yh guestFn_op_call)h(Yh guestFn_generic_call)en ->Yi5 en ev) ->YfXJ(fun _ _=>True)start -> (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->Yev entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxF en a) -> (forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',reached QG.entry_call start(Yh guestFn_frame_start)entry ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) -> (f=strlit "move_ether" \/f=strlit "run_precompile") ->reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yah r ->YEE u bs tx msg fence first((ev,rec)::tail) ->YEE t' bs tx msg fence first((ev,rec)::tail)) ->forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yb8 x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower+1<=clock y ->Ywj start x bs tx msg fence first ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->w2n b=241 ->(forall ev,YF(dec_clock x)ev ->Yae(dec_clock x)ev) ->Ywj start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits Prot P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(Op4:w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=250)by(left;exact Op).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Cs0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfWa start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:YjY ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(YhF(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgW(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(Ykm YR(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(YaC YE Yz en)as(kk&W2).
pose proof(YiG _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(YaY en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Ymi start x Yb8(lower+1)M(Yac _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yj h=Yj(YaY en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycx h bs tx msg fence first((ev,rec)::tail) /\ Yae h ev/\YZ h/\parked_packets h tail/\YfXG start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yx h=Yx(dec_clock x))by(unfold Yx;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(Ygk(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(YiH(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yee(dec_clock x)h ev MG Buf)|]].
split;[unfold YZ,YaI in*;rewrite Gl;exact Arena|split;[exact(YfRA(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfXH start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(Yg2 en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfXu YR(dec_clock x)(YaY en(n2w(w2n b)))z(w2n b)rv Op4(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yax(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yay _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya8 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yj y=Yj t)by(rewrite End;exact HEnd).
destruct(call_op input ctxt s0 k h t root stack ev rec tail l bs tx msg fence first value lower D RootG Mh Nest Geo(Writers h ev rec tail l RootG)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h en' ev RootG Evh R)P1(P2 ev rec tail) (Yac _ _ _ D)U P ltac:(lia)Prot HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yx y=Yx t)by(unfold Yx;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(Ygk t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(YiH t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfWc start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfXU start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfXv YR(dec_clock x)(YaY en(n2w(w2n b)))z(w2n b)exn Op4(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yax(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(Yay _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfY2 start h t root stack ev rec tail l bs tx msg fence first exn Cs0 RootG Mh Nest(Writers h ev rec tail l RootG)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yx uu=Yx t).
{ exact(f_equal(@Yx _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(Ygk t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(YiH t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yei(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfXX(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yx y=Yx u)by exact(f_equal(@Yx _)End).
pose proof(Ygk u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(YiH u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a A;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfWc start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.
  End QbF7.
Module Q49.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qaz QbZ QSV.
Open Scope N_scope.
Import finite_map.
Import QN QJ.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QT QaM Qaz QbZ QSV QN QJ Qab QFI Qao.
Local Opaque evaluate source_work Yi Yh.
Definition YjF(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_create") |_=>false end.
Definition create_args:=match prefix_target YjF[] (Yh guestFn_op_create)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example create_cut:prefix_target YjF[] (Yh guestFn_op_create)=Some(DecCall(strlit "started")One(strlit "generic_create")create_args after_started).
Proof. vm_compute;reflexivity. Qed.
Lemma YfY3:FLOOKUP Yi(strlit "generic_create")=Some((match guestFn_generic_create with Function f=>params f|_=>[]end),(Yh guestFn_generic_create,One)).
Proof. vm_compute;reflexivity. Qed.
  End Q49.
Module QbF8.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QT QaM QbZ QSV.
Open Scope N_scope.
Import finite_map.
Import QdL Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import Qbd QaP Qex QaH FrameIterationWork.
Import Qbs.
Import QDC.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qff Qbb SiteTracker.
Import Qkj.
Import QT QN Qao Qa3 Qoa Qa6 Qbo QJ.
Import MessageFields.
Import QsY QBj QaM QeL QZO QDc Q49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdL Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import Qbd QaP Qex QaH FrameIterationWork.
Import Qbs.
Import QDC.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qff Qbb SiteTracker.
Import Qkj.
Import QT QN Qao Qa3 Qoa Qa6 Qbo QJ.
Import MessageFields.
Import QsY QBj QaM QeL QZO QDc Q49.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YfY4 f:=bool_decide(f=strlit "require_not_static") ||bool_decide(f=strlit "extend_memory_cost1") ||bool_decide(f=strlit "words_of").
Definition YfY5 f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "compute_contract_address").
Definition YfY6 f:=cc_bnd f||YfY4 f||YfY5 f.
Example create_prefix_checked:Yjp Yni(effect_function YfY6 5)(before_mark YjF(Yh guestFn_op_create))=true.
Proof. vm_compute;reflexivity. Qed.
  End QbF8.
Module Qky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdL Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import Qbd QaP Qex QaH FrameIterationWork.
Import Qbs.
Import QDC.
Import QeU Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qff Qbb SiteTracker.
Import Qkj.
Import QT QN Qao Qa3 Qoa Qa6 Qbo Qaj QJ.
Import MessageFields.
Import QsY QBj QaM Qb9 QeL QZO.
Import asm.
Import Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP.
Import MessageFields.
Import QbM QwY Qje QiS Qjz.
Import QD7 Q2f Qkj QRI Qa6 Qwi Qub Qbb Qgz QAt Qbz QmG QQa.
Import QbF2 QsY.
Import QN QT QJ QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qb9 Qao QE6.
Import ProtectedGlobal Qa3D Qaj.
Import QDc.
Import Base.
Import Qbo QT QaM QbZ QSV QN QJ QDc.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QDc.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfY7(g:funname)(p:prog 64):bool:=match p with Seq(If _(Seq(panLang.Call _ f _)_)panLang.Skip)_=>bool_decide(f=g) |_=>false end.
Definition gc_wr f:=bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "warm_address") ||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "account_deployable") ||bool_decide(f=strlit "increment_nonce").
Definition gc_bnd f:=YcP f||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||bool_decide(f=strlit "credit_state_gas_refund") ||gc_wr f.
Definition YfY8(p:prog 64):bool:=YfXj p||match p with panLang.Store a e=>Ywn[64;72;184]a e|_=>false end.
Definition YbU:=Yh guestFn_generic_create.
Definition gc_m1:=YfY7(strlit "stack_push").
Definition gc_m2:=YfY7(strlit "increment_nonce").
Definition gc_t1:=match prefix_target gc_m1[]YbU with Some q=>q|None=>panLang.Skip end.
Definition gc_c1:=match gc_t1 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition YfY9:=match gc_t1 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition Yhs:=match gc_t1 with Seq _ b=>b|_=>panLang.Skip end.
Definition gc_t2:=match prefix_target gc_m2[]Yhs with Some q=>q|None=>panLang.Skip end.
Definition gc_c2:=match gc_t2 with Seq(If c _ _)_=>c|_=>panLang.Const(n2w 0)end.
Definition gc_col:=match gc_t2 with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition Yc4:=match gc_t2 with Seq _ b=>b|_=>panLang.Skip end.
Example gc_cut1:prefix_target gc_m1[]YbU=Some gc_t1/\gc_t1=Seq(If gc_c1 YfY9 panLang.Skip)Yhs.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_cut2:prefix_target gc_m2[]Yhs=Some gc_t2/\gc_t2=Seq(If gc_c2 gc_col panLang.Skip)Yc4.
Proof. split;vm_compute;reflexivity. Qed.
Example gc_checked:Yjp YfY8(effect_function gc_bnd 5)(before_mark gc_m1 YbU)=true/\ Yjp YfY8(effect_function gc_bnd 5)YfY9=true/\ Yjp YfY8(effect_function gc_bnd 5)(before_mark gc_m2 Yhs)=true/\ Yjp YfY8(effect_function gc_bnd 5)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
    Lemma Yj0 {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->Yj t=Yj s ->rj_inv o ev rec tail l bs tx msg fence first s ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N E I.
apply(YV6 o s t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)E)|exact(f_equal(@be 64 _)E)|exact I].
unfold Yx;rewrite(f_equal(@memory 64 _)E:memory t=memory s),(f_equal(@globals 64 _)E:globals t=globals s);reflexivity.
Qed.
      End Qky.
Module QVm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdL Qmk.
Import QaR QfR Qqm.
Import QnJ Q2f QPr QD7.
Import Qbd QaP Qex QaH FrameIterationWork.
Import Qbs.
Import QDC.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qbb SiteTracker.
Import Qkj.
Import QT QN Qao Qa3 Qoa Qa6 Qak QG QJ.
Import MessageFields.
Import QaM QeL QZO.
Import asm.
Import Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP.
Import MessageFields.
Import QbM QwY Qje QiS Qjz.
Import QD7 Q2f Qkj QRI Qa6 Qwi Qub Qbb Qgz QAt Qbz QmG QQa.
Import QbF2.
Import QN QT QJ QPa QG QPO Qoz Qtb QbL Qak QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import Base.
Import QT QaM QbZ QSV QN QJ Q49.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Q49 Qky.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma dcall_ret {F} k sh f args q(s w:state 64 F)r:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return r),w) ->exists b ls rt z v w',QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ shape_of v=sh/\shape_of v=rt/\ evaluate(q,set_var k v(set_locals(locals s)z))=(Some(panSem.Return r),w') /\Yj w=Yj w'.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z,v,w';split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
Qed.
Lemma YfYA {F} k sh f args q(s w:state 64 F)tag ex:evaluate(DecCall k sh f args q,s)=(Some(Exception tag ex),w) ->exists b ls rt z,QJ.entry_call s f args b ls rt/\ ((evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag ex),z) /\Yj w=Yj z) \/exists v w',evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\shape_of v=sh/\shape_of v=rt/\ evaluate(q,set_var k v(set_locals(locals s)z))=(Some(Exception tag ex),w') /\Yj w=Yj w').
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]).
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
- destruct(andb _ _)eqn:Sb in E;[|discriminate E].
apply Bool.andb_true_iff in Sb as(S1&S2);apply bool_decide_spec in S1,S2.
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(q,_))as[r' w']eqn:Q;injection E as -> <-.
exists b,ls,rt,z;split;[exact En|right;exists v,w';split;[exact Bb|split;[exact S1|split;[exact S2|split;[exact Q|reflexivity]]]]].
- injection E as<- <- <-.
exists b,ls,rt,z;split;[exact En|left;split;[exact Bb|reflexivity]].
Qed.
Lemma YfYB {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "generic_create")create_args b ls rt ->b=YbU.
Proof. intros C(vs&_&Look&_);exact(Yak _ _ _ _ _ _ _ _ _ C YfY3 Look). Qed.
Lemma frame_set_var {F}(z:state 64 F)k v l:Yj(set_var k v(set_locals l z))=Yj z.
Proof. reflexivity. Qed.
    End QVm.
Module QbF9.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qak.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qwf Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq QG.
Import SourceSemantics.
Import QT QN QU QdF Qao Qab QdL.
Import asm.
Import Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qub Qo3.
Import Ql8 Qwi Qgz Qab QT QN QU Qao Qa3 Qoa Qa6 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ.
Open Scope N_scope.
Import QbF2 QbM.
Import FrameIterationWork Qbd Qfo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QC7 Q4B QCl QdF Qbd FrameIterationWork Qfo.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT QRI Qwf.
Import Qbq.
Import QdF QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Qwi QU Qoa Qa6 QaM Qak QG.
Import ProtectedGlobal Qau Qa8.
Import Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ QbF2 QbM Qbd Qfo Qa3.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import Qak QPj QjT Qbq QG Qa4.
Import QaP Qkt.
Import QCl.
Import QBF.
Import QbM QwY Qje QbBu QiS Qjz.
Import QDC.
Import QRI Qwf.
Import FrameIterationWork.
Import QmG QQa.
Import QdF QdL Qmk.
Import QaR QfR Qqm QJ.
Import QU Qao Qa6 QN QT QnJ Q2f QPr QD7 Qa3.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO.
Import QbF2.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qex QaH Qbs.
Import QPj QjT Qbq.
Import QaP.
Import QCl.
Import QbM QwY Qje QbBu QiS Qjz.
Import QDC.
Import QRI Qwf.
Import QmG QQa.
Import QdF QdL Qmk.
Import QaR QfR Qqm.
Import Qa6 QnJ Q2f QPr QD7.
Import Qbz.
Import QU2.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz.
Import Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO QbF2.
Import QN QT QJ QU QPa QG QPO Qoz Qtb QbL Qak QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import QC7.
Import Qa9F Q4B Qfo Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYC {F} root(start s z:state 64 F)op ret:op=240 \/op=245 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y01 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(Y01 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(Y01 op)[](Yh(Yax op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YfYD {F} root(start s z:state 64 F)op exn:op=240 \/op=245 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(Yh(Yax op))en/\ Yj en=Yj s/\evaluate(Yh(Yax op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y01 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(Y01 op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(Y01 op)=Some([], (Yh(Yax op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(Y01 op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yax op)).
{ assert(Look:lookup_code(code s)(Y01 op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yax op),en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
    End QbF9.
Module QbFA.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qff Qak.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq QG.
Import SourceSemantics.
Import QT QN Qao Qab QdL.
Import asm.
Import Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL QBj Qi7 SiteTracker Qub Qo3.
Import Qff Ql8 Qwi Qgz Qab QT QN Qao Qa3 Qoa Qa6 QaM Qbo Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qbz Qao QwY Qje QiS Qjz QN QT QJ QFf.
Open Scope N_scope.
Import QbF2 QsY QbM.
Import FrameIterationWork Qbd.
Local Opaque Yi guestAst evaluate dispatcher.
Import QDc.
Import Qak QJ QT QN Qab Qbd FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT QRI.
Import Qbq.
Import QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QAt QlD QeL QBj Qi7 Qub Qo3 Qff Qwi Qoa Qa6 QaM Qbo Qak QG.
Import ProtectedGlobal Qau Qa8.
Import Qbz Qao QwY Qje QiS Qjz QN QT QJ QFf QbF2 QsY QbM Qbd Qa3.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import Qak QPj QjT Qbq QG Qa4.
Import QaP Qkt.
Import QBF.
Import QbM QwY Qje QiS Qjz QFf.
Import QDC.
Import QRI.
Import FrameIterationWork.
Import QmG QQa.
Import QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qao Qa6 QN QT QnJ Q2f QPr QD7 Qa3.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qff Qbb SiteTracker.
Import QFI Qkj.
Import MessageFields.
Import QBj QaM QeL QZO.
Import QbF2 QsY QDc Qbo.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qbo Qau Qa8.
Import Qex QaH Qbs.
Import QPj QjT Qbq.
Import QaP.
Import QbM QwY Qje QiS Qjz QFf.
Import QDC.
Import QRI.
Import QmG QQa.
Import QdL Qmk.
Import QaR QfR Qqm.
Import Qa6 QnJ Q2f QPr QD7.
Import Qbz.
Import QU2.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz.
Import Qff Qbb SiteTracker.
Import QFI Qkj.
Import MessageFields.
Import QBj QaM QeL QZO QbF2 QsY.
Import QN QT QJ QPa QG QPO Qoz Qtb QbL Qak QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QDc.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qky QbF8 Q49.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YfYE:=match prefix_target YjF[] (Yh guestFn_op_create2)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example create2_cut:prefix_target YjF[] (Yh guestFn_op_create2)=Some(DecCall(strlit "started")One(strlit "generic_create")YfYE after_started).
Proof. vm_compute;reflexivity. Qed.
Definition YfYF f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_create2_contract_address").
Definition YfYG f:=cc_bnd f||YfY4 f||YfYF f.
Example create2_prefix_checked:Yjp Yni(effect_function YfYG 5)(before_mark YjF(Yh guestFn_op_create2))=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfYH {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "generic_create")YfYE b ls rt ->b=YbU.
Proof. intros C(vs&_&Look&_);exact(Yak _ _ _ _ _ _ _ _ _ C YfY3 Look). Qed.
  End QbFA.
Module QEJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qbb Qao Qat QZ Qa6 Qaa QN QT QnJ.
Import Parameters SourceSemantics.
Import QaZ Qab Q2f QaS QPr.
Import SourceAllocation.
Import QD7 Qma Qbz Qat Qa3 QwD QbW.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import QZ QbK QDC Qa3.
Import Qbz QwD Qat QaS QaG Qma.
Import Qbs.
Import Qbb Qa6 Qvi Qbu.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QdU QAt QVr.
Import QlD QeL Qi7 SiteTracker Qgz Qub Qo3.
Import Qaa Ql8 Qwi QbW.
Import SourceSemantics.
Import Qab.
Import SiteTracker.
Import QT QN QZ Qao Qoa QaZ QaM Qbu Qaa QbK QJ.
Import MessageFields QaG.
Import Qkj Qa6 QDC Qvi Qwi Qkt QPj QjT QaR Qa4 QRI QVr Qbb QaS QbW.
Import FrameIterationWork.
Import QAt Qma Qat Qbz QdU Qgz Qa3 Qub Qbq.
Import SourceSemantics Parameters.
Import Qau Qa8 QwY Qje QiS Qjz.
Import Qfs Qgz Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QwD.
Import Qub Qbu QaP Qa6.
Import Qaa.
Import MessageFields.
Import QbM Qvi QbW QaG.
Import QD7 Q2f QaS Qbz QmG QQa QdU.
Import QaM QeL QZO.
Import QbF2.
Import QN QT QJ QPa QPO Qoz Qtb QbL QZ QBF QbK Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QAt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
  Lemma YKQ {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YaB s ev rec ->YaB t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gk Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off).
{ intros off Small;apply Mem;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in*.
change(Y0C(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
  Lemma YfYI {F}(x y:state 64 F)root stack ev rec tail l(sp:word 64):nested_frames root stack((ev,rec)::tail) ->memaddrs y=memaddrs x -> (forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall low,YaK low(globals x) ->YaK low(globals y)) ->w2n sp<=w2n rec ->(forall a,w2n sp<=w2n a ->memory y a=memory x a) ->(forall a,Yev x ev a ->memory y a=memory x a) -> (forall p r b len,List.In(p,r)tail ->YeO x p b len ->forall a,YC b len a ->memory y a=memory x a) ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Dom Gk Grow SpRec High Own Seg(Sx&Px&Plx&L88).
destruct(YaL _ _ _ N)as((Fe&Gap&Rs) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YTb x ev rec tail Px)as(hp&Hp).
assert(Hev:forall a,w2n rec<=w2n a ->memory y a=memory x a)by(intros a A;apply High;lia).
split;[exact(YKQ x y ev rec Fe Gap Gk Hev Sx)|split].
- apply(YUt x y root stack ev rec tail hp N Px Hp Dom Grow);[|intros a A;apply High;lia|exact Seg].
exact Own.
- assert(G88:Yl y ev 88=Yl x ev 88).
{ unfold Yl;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G8:Yl y ev 8=Yl x ev 8).
{ unfold Yl;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(G232:Yl y ev 232=Yl x ev 232).
{ unfold Yl;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros b0 c Bb Cc;rewrite G8 in Bb;rewrite G232 in Cc;exact(Plx b0 c Bb Cc)|rewrite G88;exact L88].
Qed.
End QEJ.
Module Qy7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QJ QG QQ QeF QaT Qae Qab QU Qat Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX Qa0 Qat Qac QbL Qbb QgT QaK Qg7 Qau QbC Qbi.
Import Qa8 QsM Qg2 Qbl Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qbl Qbi QaK Qat Qau QaT Qae QbC Qa0.
Import SourceSemantics Parameters.
Import QcX Qan QQ Qai QJ QaK QG Qae Qat.
Import SourceSemantics.
Import QcX Qai.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qbl QaT QG QU Qac Qhf Qan QaD QbY Qab Qau Qfw Qa0 Qa8 QbC Qat QaK Qbs.
Import Ast HostMemory.
Import QaD QT QU Qan QQ Qac QgT Qab QJ QY Qbi QaK QG Qae Qbs.
Import asm.
Import Qa3 Qoa Qa6 QY QG.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp.
Import Qbl Qau Qae Qa0 QaD QT QU QQ Qn9 Qac QJ Qab QaT QqS Qa8 Qat QeF Qg7 QbC.
Import QsM QcX Qj9 QAz Qao QaK Qbi QgT QQf Qg2 Q1u.
Import Parameters SourceSemantics.
Import QT QaQ Qa0 Qbl QnJ QaK Qau Qa8 QaT Qat Qae Q9a Qg2 Q1u QtS QgT Qbi Qbs Qb9j QYK.
Import extra.
Import QT QU QQ QaP Qh5 Qeg QJ QmM Qai QG Qhl Qgv QY Qae Qj7 Qab Qh7 Qat QaT QaD Qbl QaM Qan Qac QbM QQ8 QSQ Qb9j.
Open Scope N_scope.
Import QbM QQ8 QSQ QZM Qb9j QYK QtS Qbi Qbs QgT Qg2 Q1u.
  Theorem YfYJ {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)row name key:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Ylx s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfK _ _)Apart b len Own)Cell).
Qed.
Theorem YfYK {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)ret:Y7 s bs tx msg fence first owns ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&Parts& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(YpV s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Ylx s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YfK _ _)Apart b len Own)Cell).
Qed.
  Definition tracked(owns:word 64->N->Prop)(bs a:word 64):=w2n bs<=w2n a/\exists b len,owns b len/\YC b len a.
Definition frozen {F}(owns:word 64->N->Prop)bs(s0 u:state 64 F):=forall a,tracked owns bs a ->memory u a=memory s0 a.
Lemma frozen_frame {F} owns bs(s0 u v:state 64 F):Yj v=Yj u ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros E Fz a T;rewrite<-(Fz a T);exact(f_equal(fun st:state 64 F=>memory st a)E). Qed.
Lemma frozen_owned {F} owns bs(s0 u v:state 64 F):(forall b len a,owns b len ->YC b len a ->memory v a=memory u a) ->frozen owns bs s0 u ->frozen owns bs s0 v.
Proof. intros K Fz a(Lo&b&len&O&C);rewrite(K b len a O C);exact(Fz a(conj Lo(ex_intro _ b(ex_intro _ len(conj O C))))). Qed.
Theorem tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqm _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhO s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns bs s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycs s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhO s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns bs s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf3y mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf3z mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns bs s0 mark marked(YfYK mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycs marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhO marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns bs s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycs done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhO done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns bs s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YnI(Yh guestFn_get_account_optional).
Theorem tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns bs s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root start(fun u=>RM u/\RO u/\frozen owns bs s0 u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf3p true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns bs s0 s u(YfYJ s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(Y1Y s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEP s u key Addr Mark)as Au.
destruct(Yzc _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycs u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhO u t _ _ _ _ _ _ Same RuO)(frozen_frame owns bs s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycs u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhO u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns bs s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf3p false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns bs s0 mark marked(YfYJ mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(Y1Y mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YEP mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycs last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhO last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns bs s0 last t Exit Lf))).
Qed.
Lemma tracked_below {F}(u:state 64 F)bs tx msg fence first owns hp a:Y7 u bs tx msg fence first owns ->Yn u hp ->tracked owns bs a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yn in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
  Lemma witness_tri input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHE(Yh guestFn_get_account)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns bs s0 u).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf45 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
  End Qy7.
Module QbFB.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qg4 QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import QU Qac Qhf QaD QbY Qab Qau Qfw Qa8.
Import alignment.
Import QeF QcX Qj9 Qbk Qao QQf Qaiu QajT QaK QgT Qb9g Qb9m QrE Q6d QN QT Qad Qae QQ QU QaD.
Import SourceSemantics Parameters.
Import QG QJ QQ Qab.
Import extra.
Import QJ QaM Qab QU Qas.
Import Base.
Import words alignment.
Import panSem.
Import Qau QaT Qah QQ Qai Qae Qad.
Import QcX QT QJ QN QG QaK Qbs.
Import Ast HostMemory.
Import QaD QT QU Qah QQ Qac QgT Qab QJ QY QaK QN QG Qae Qbs Qad.
Import asm.
Import Qa3 Qoa Qa6 QY Qah.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp QrE.
Import QG Qh7 Qhx Qbk QaX QbL Qbb Qa8.
Import Qau Qae QeF QaD QcX QT QU QQ Qn9 QQf Qac QgT Qj9 QJ Qab QN QaT Qad Qg7 QaK Qao.
Import Parameters SourceSemantics.
Import QnJ QaK Qau Qa8 Q9a QgT Qbs QN QT QU QQ QaP Qad Qh5 Qeg QJ QmM Qai QG Qhl Qgv QY Qae Qj7 Qab Qh7 Qbk QaT QaD QaM Qac QbM QSQ.
Open Scope N_scope.
Import Qb9o QSQ QbM.
Local Opaque Yi guestAst evaluate.
  Theorem YfYL input ctxt s0 k st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start block_lookup_tail st ->Yam st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->memory last addr=memory st addr.
Proof.
intros D start Root Tables Key Sp Cap Floor U P Run Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yqm _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycs st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yj m));rewrite Entry;exact Ms).
pose proof(Yf3c m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(Yf47 m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&h&H&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
assert(G:forall k,List.In k YxW ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Wsys.
destruct(indexed_witness_nibble_order input ctxt s0 k before D Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold YxW;cbn[List.map List.In];tauto]).
pose proof(YdyZ input ctxt s0 k before done_ rv nib addr h sp lower D Wsys Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yy)with scratchStart in Lim;lia)Read)as W.
change(memory(Yj last)addr=memory(Yj st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yj before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
Local Definition optional_tail_h:=YnI(Yh guestFn_get_account_optional).
  Theorem YfYM input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
pose proof(account_mark_step true en after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(Yda9 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Ydbx en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxW)by(unfold YxW;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yh guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yzc _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Yda9 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Ydbx m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya8 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfYL input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
  End QbFB.
Module QQM.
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
Import Qbr Qa2 ProtectedGlobal QaH.
Import panSem.
Import QEv QN Qda Qbr QQ QT QJ.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import Qa2 QaM QvB.
Import QkC.
Import QN QJ ProtectedGlobal.
Import Qch QbI Qav Qfe.
Import alignment.
Import QaS Qfj Qc7 QkC Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QaS QPr.
Import SourceAllocation.
Import QD7.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import QDC Qa3.
Import Qbz QaS.
Import Qbs.
Import Qbb Qa6.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qa2 QlD QeL QQ Qi7 SiteTracker Qgz Qub Qo3.
Import Ql8 Qwi.
Import SourceSemantics.
Import Qab.
Import Qa2.
Import SiteTracker.
Import QT QN Qao Qoa QaM QJ.
Import MessageFields.
Import Qkj Qa6 QDC Qwi Qkt QPj QjT QaR Qa4 QRI Qbb QaS.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq QQ.
Import SourceSemantics Parameters.
Import Qau Qa8 QwY Qje QiS Qjz.
Import Qfs Qgz Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qav.
Import Qub QaP Qa6.
Import MessageFields.
Import QbM.
Import QD7 Q2f QaS Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QN QT QJ QbI QPa QPO Qoz Qtb QbL QBF QQ Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6.
Import Qa2 ProtectedGlobal Qa3D.
Import QAt.
Open Scope N_scope.
Import QhN QMm Qcv.
Local Opaque Yi guestAst evaluate.
  Example get_account_frame_globals:call_global_check(strlit "ev")(enabled(YGB(strlit "ev")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "cur_cont")(enabled(YGB(strlit "cur_cont")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "evm_empty")(enabled(YGB(strlit "evm_empty")))(Yh guestFn_get_account)=true/\ call_global_check(strlit "frame_mem_ptr")(enabled(YGB(strlit "frame_mem_ptr")))(Yh guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example get_account_scratch_check:arena_check YdcG(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Example get_account_heap_checks:check_marks[] (Yh guestFn_get_account)=true/\Yg5(Yh guestFn_get_account)=true/\ excludes_site YmH YmR(Yh guestFn_get_account)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YMB {F}(s t:state 64 F)sp v:mapped s ->YmF sp(globals s) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return v),t) ->YmF sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypm YqW(@YsZ(YmF sp)F) (@YDq(YmF sp)(YWb sp)F)YdcF YdcD(YdcE sp))as Env.
exact(Ypr _(YWb sp)_ Env _ get_account_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem Yt1 {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_get_account,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct get_account_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbN _ _(@YnJ F _)_ G1 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G2 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G3 s t r C Run).
- exact(YbN _ _(@YnJ F _)_ G4 s t r C Run).
Qed.
Theorem YfYN {F}(s t:state 64 F)low ret:code s=Yi ->YaK low(globals s) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof.
intros C Init Run;destruct get_account_heap_checks as(A&B&Cc).
exact(Yh2 _ s t low ret C A B Cc Init Run).
Qed.
End QQM.
Module QjI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qb2N QaD QT QU Qaw Qan Qah QQ Qac QbB QgT Qab QJ Qfn QhJ QY Qbi QaK QN QtL QG Qae Qbs Qad Qat.
Import words.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QU Qat Qaa QZ Qh7 Qhx.
Import lemmas.
Import QaD.
Import Parameters.
Import alignment.
Import QaX Qat Qaf Qac QbL QhJ Qbb QgT QaK Qg7 Qau Qbi.
Import Qa8 QaC Qas.
Import Base.
Import panSem.
Import QaC Qbi Qat Qau QaT Qaw Qan Qah QQ Qai Qaf QJ QaK QN QG Qae Qad.
Import SourceSemantics.
Import Qai.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qah QaT QG Qaw QZ QU Qaa Qac Qhf Qan QaD QbY Qab Qau Qfw Qa8 QaC Qat QaK Qbs.
Import asm.
Import Qa3 Qoa Qa6 QaZ Qaf QY Qah QG.
Import ProtectedGlobal.
Import QLu QaM QIL Qadp.
Import QZ Qaa Qau Qae QaD QT QU QQ Qn9 Qac QJ Qab QN QaT Qad Qa8 Qat Qg7.
Import QaC Qao QaK Qbi QgT Qeh Qgo.
Import Parameters SourceSemantics.
Import QN QT QaQ QaC QnJ Qaa QZ QaK Qau Qa8 QaT Qat Qae Qad Q9a QtS QgT Qbi Qbs QTg Qb9j QYK.
Import extra.
Import QaP Qbw Qaa Qh5 Qeg QmM Qai Qhl Qgv QY Qj7 Qh7 QaT QZ Qan Qac.
Import QxJ Qb9j QYK QtS QTg Qbi Qbs.
Import Qat QaK QgT Qeh QN QT Qad Qae Qdc QbB QaD Qaf QG Qaw QQ QJ QaM Qab QU Qb9o QRr QhJ QtL QbM.
Import option.
Import ProtectedGlobal QaH.
Import Qad QN QU Qbw QQ QT QJ.
Import alist.
Import panProps.
Import QbB.
Import Qgb QaM QvB QG Qah Qaw.
Import Qaf ProtectedGlobal.
Import QY Qan Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb QU Qao Qat QZ Qa6 Qaa QN QT QnJ QaZ QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QaC QaK Qbi QU2.
Import QbDU Qhz Qbw QlD Qi7 Qo3.
Import QDC QjT QaR QRI Qwf QVr.
Import Qma Qat Qbq Qai.
Import QwY Qje QiS Qjz.
Import Q9c QaQ Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QgC Qae Qsf.
Import QaP.
Import MessageFields.
Import QbM QfB.
Import QD7 Q2f Qad Qbz QeC QmG QQa.
Import QaM QeL QZO.
Import QbF2 QaD.
Import QPa QG QPO Qoz Qtb QbL QBF Qcu QsL QU5 QY Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt QsY QEJ.
Import Qaw Qah QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu QUO Qkj Qfs Qwi QN QT QU Qaa QZ Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ Qaf Qac.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QZ QfG QaH Qaf QY Qa4 QaR Qab QaD.
Import Qac FrameIterationWork.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah Qaw QbCU QbCY QbCX Qgk Q9c QbCP.
Import ProtectedGlobal.
Import QT QN QJ Qao Qaa QU QQ QbCe Qo7 QbCk Qi7 QaZ Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QUO QAt QVr Qsf QfB Qma QgC QeC Qbz QaK QaC Qbi Qbb Qat QaQ.
Import list.
Import QbDS QV5 QeC QaQ Qbz QgC QAt QVr Qsf QfB QaZ QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QG5.
Import Q4L QT QN QU QZ QQ Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO Qa3 Qa4.
Import ProtectedGlobal.
Import QaH Qaf QG Qah QPr QnJ.
Import Qbz Qit Qac QgT Qbi Qa8 QD7.
Import QsL FrameIterationWork.
Import QgC QJ Qbs QaQ Qh5 QaZ Qbb Qgn QaP Qy7 QbFB QQM QEJ QUO Qma Qsf QeC Q8d QfB QT QN QU Qj4 QbL QsC Qmk Qao Qa6.
Import MessageFields Qaa.
Import QG5 QQ Qad QaC QZ Qab QaK Qat Qau QaT Qae.
Open Scope N_scope.
Import QbFB QTg Qy7 Qbw Qfn Qeh Qgo.
Local Opaque Yi guestAst evaluate.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Example optional_decl_k:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YNW input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n YG<=w2n hp<=w2n Yy) -> (forall u v hp next,R u ->table_heap_frame u v hp next ->R v) -> (forall en last v,reached root scope(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->R en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Visit))as Ms.
rewrite YwS in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:R mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykd _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached root scope YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp&Ptr&Align&Low&High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next&Alloc&_).
exact(Transfer b u hp next Tb Alloc).
Qed.
Theorem tri_account_tables_k input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->YHE root scope(fun u=>RM u/\RO u/\frozen owns bs s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns bs s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YNW input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns bs s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycs u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhO u v bs tx msg fence first owns E B)(frozen_frame owns bs s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Yt7 u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YiX s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(tri_optional_account_tables root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Y5B input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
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
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YfYM input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
Theorem YPJ input ctxt initial k en z ret lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros D start At U P Run Low N(Lx& (owns&Rt&Res) &Ox)RM Sponge key Kp Kb Ka Sp SpLo SpRec.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst initial D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(Yrm en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y5B input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp A ltac:(lia)U P Run Low)).
pose proof RM as(hp0&old&fresh&warm&H0&Al0&Hi0&BsTx&TxF&Fence&Msg&First&_).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->YC b len a ->memory z a=memory en a).
{ intros b len a Ob Mb Cw;apply Fz;split;[unfold YC in Cw;lia|exists b,len;split;[left;exact Ob|exact Cw]]. }
pose proof Lx as(Sx&Px&_).
pose proof Px as(Act&Tl&_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Frames:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n sp<=w2n r/\YC4 en p r).
{ intros p r[E|I].
- injection E as<- <-;exact(conj Fe(conj SpRec(Yfh en ev rec Act))).
- destruct(Ymd _ _ _ _ _ N p r I)as(Hr&Fp);split;[exact Fp|split;[lia|exact(Yfh en p r(Tl p r I))]]. }
assert(Hdr:forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yl en p 136=panSem.Word tab ->w2n sp<=w2n tab/\w2n tab+88<=w2n p).
{ intros p r I tab T;destruct(Frames p r I)as(Fp&Sr& (tab' &keys&nodes&ord&cap&size&stride&P136&D1&Order&W1&Rb&L1)).
rewrite T in P136;injection P136 as<-;pose proof Order as(O1&O2&O3&O4&E);lia. }
destruct(YTb en ev rec tail Px)as(hp&Hp).
  assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMB en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
split.
- apply(YfYI en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+intros low A;exact(YfYN en z low ret(proj1 Men)A Run).
+intros a A;destruct(YzO en ev rec hp a(Yfh en ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
*destruct(YK6 en ev rec hp a(Yfh en ev rec Act)Fe Hp A Below)as(b&len&Rs&Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
*apply High;lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*subst a;apply High;pose proof Fe as(Lo&Ro&_);change scratchEnd with 2965299200 in Ro;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros p r b len I Rs a Cw;destruct(Res p r(or_intror I)b len Rs)as(Ob&Mb);exact(Track b len a Ob Mb Cw).
- split.
+exists O;split;[exact ROz|].
intros p r I b len Rsz.
destruct(Frames p r I)as(Fp&Sr&Pp).
pose proof Fp as(Lp&Rp&_);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab&keys&nodes&ord&cap&T136&_).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' &k1&n1&o1&c1&z1&t1&P136x&D1&Order&W1&Rb&L1);pose proof Order as(O1&O2&O3&O4&O5);lia. }
assert(P136:Yl en p 136=panSem.Word tab)by(unfold Yl in*;rewrite<-K136;exact T136).
destruct(Hdr p r I tab P136)as(Ht&Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(YCb en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r I b len Rse)as(Ob&Mb);exact(conj(or_introl Ob)Mb).
+intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off&Off& ->)|Hh] &_);[rewrite Yo by(pose proof Fe as(_&Ro&_);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
  Lemma Ygr {F}(s:state 64 F)bs tx key:Yb2 s bs tx ->Yem s bs tx key ->account_key_phase true s tx key/\Yfn s bs key.
Proof.
intros(Ar&Bi)[(Hi&Fit)|(Ha&Hb)];split.
- left;exact(conj Ar(conj Hi Fit)).
- left;exact(conj Bi(conj Hi Fit)).
- right;exact Ha.
- right;exact Hb.
Qed.
End QjI.
Module QhU.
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
Import Parameters.
Import Qbr Qpa Qx6 QT Qag Qaw QYJ Qav QaW Qah Qc7 Qa7 QaxN Qbg Qbp QaY Qcr QcT QQ Qac Qaf Qaq QJ QgN QaS QbF QbP QY QaxM Qks QN QG QlJ Qfi Qdm Qae Qak QaA Qar Qao7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YfYO(p:prog 64):=match p with|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=strlit "ws" /\f=strlit "alloc") |_=>false end.
Example ws_key_marks:forallb(YaF YfYO Y3P)(functions guestAst)=true/\ forallb(YaF YfYO writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfYP {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSG,s)=(None,t) ->reached YFh t p u ->YfYO p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeIy s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(YnQ YFh t(w2n key+128)Ct _ YfYO(proj2 ws_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YfYQ {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YfYO Y3P p=true ->YfYO target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 ws_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma YfYR {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YfYO Y3P a&&arena_check YAd a)xs=true ->mapped e ->YZ e ->YfYO p=true ->reached(YRP xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YUj e(List.app xs[YSG])))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YfYQ YSG YFh e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YfYP e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YfYQ a(YRP rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAd YJO _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YfYS {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YfYO p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y74 start))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRP YeJ0))en p u)in Tail.
destruct(YfYQ YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YfYR YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy4 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y74,YUj;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Import SourceSemantics.
Import Ast.
Import Parameters.
Local Transparent Yi.
Example ws_pointer_after_init:forallb(Qag.entry_ok(strlit "ws")Ydx)(functions guestAst)=true/\keeps_key(strlit "ws")Ydx YeH=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfYT input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->exists kb ws,FLOOKUP(globals st)Yeu=Some(ValWord kb) /\ FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\w2n kb+128<=w2n ws.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:YeH<>discard "state_init" YFR)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YJ _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykz _ _ _ _ Returned). }
destruct(Ydsc(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbLU input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
assert(Alloc:reached QG.entry_call start(Ymg(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YfYS start _(Ymg(strlit "ws")40)M(Yac _ _ _ D)eq_refl Alloc)as(kb&_&_&_&Key&base&H&BoundKey&_).
unfold Yn in Incoming;rewrite Incoming in H;injection H as<-.
exists kb,ws;split;[|exact(conj(proj1 Own)BoundKey)].
change(FLOOKUP(globals last)Yeu=Some(ValWord kb)).
rewrite(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yh guestFn_state_init,set_locals ls(dec_clock pre)) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run).
exact Key.
Qed.
Theorem YfYU input ctxt s0 k sys p s kb ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n kb+128<=w2n ws.
Proof.
intros D start Root Path Key World.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _ C _ _ Reach)as Cs.
pose proof(reached_trans _ _ _ _ _ _ From Path)as Site.
destruct(YfYT input ctxt s0 k st D Reach)as(key&world&Key' &World' &Room).
rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))YeH st p s Cs eq_refl Site)),Key' in Key.
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st p s Cs(proj2 ws_pointer_after_init)Site)),World' in World.
injection Key as<-;injection World as<-;exact Room.
Qed.
End QhU.
Module QbFC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QQ Qar Qax QrZ QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import QfR Qar QkB Qa0y QaNL QnT Qbr Qda Qae.
Import alignment.
Import QaNM Qjq.
Theorem YfYV {F} (s t:state 64 F)hp fp sp v:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->exists stop,Yn t stop/\ aligned 3 stop/\ w2n hp<=w2n stop<=scratchStart.
Proof.
intros M P O E.
destruct(YcR7 s t hp fp sp v M P O E)as(stop&Ptr&Bound).
exists stop;split;[exact Ptr|split;[|exact Bound]].
assert(Global:YzP(globals t));[|destruct Global as(other&Eq&Al);rewrite Ptr in Eq;now injection Eq as<-].
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&empty&z&u&Args&L&Run&Rest& ->).
rewrite(proj1 M)in L.
assert(Pre:QtJ.framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(YaFi _ _ _ _ L s _ z hp fp sp empty Pre Run)as Post.
destruct(Y6z _(panLang.Return(panLang.Const(n2w 0)))_ _ _ _ eq_refl Rest)as[Early|DB].
- rewrite evaluate_eqn in Early;cbn[evaluate_body eval]in Early;destruct(_<=?_)in Early;try discriminate Early;injection Early as _<-.
exists hp;split;[destruct Post as(_&_& (Hz&_) &_);exact Hz|exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))].
- destruct(Ybc _ _ _ _ _ _ _ _ DB)as(vs1&pc1&ls1&rt1&r&looked&u1&A1&L1&R1&Next& ->).
cbn[set_var set_locals code]in L1;rewrite(proj1(proj1 Post))in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(YaFk _ _ _ _ L1 s entry looked hp fp sp r Post R1)as PostDB end.
destruct PostDB as(M1&O1&P1&Below&High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _(proj1 M1)Next)as Decode end.
destruct(Ybc _ _ _ _ _ _ _ _ Decode)as(vs2&pc2&ls2&rt2&nd&parsed&u2&A2&L2&R2&Cache& ->).
assert(D:FLOOKUP Yi(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L2;cbn[set_var set_locals code]in L2;rewrite(proj1 M1),D in L2;destruct(_&&_)%bool;[injection L2 as<- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry)in R2 end.
destruct(YaeJ node_entry parsed hp fp sp _ M1 P1 O1 R2)as(h&Pt&Ot).
match type of Cache with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Al:YzP(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_&_&_&_&_&A&_);exact A]. }
assert(Env:@YsZ YzP F Ybd8).
{ exact(Ypm YqW(@YsZ YzP F) (@YDq YzP Y6W F)_ _ Ybkf). }
exact(Ypr _ Y6W _ Env(Seq YcR4(panLang.Return(Var Local(strlit "nd"))))eq_refl start u2 _(YI _ node_entry _ _ R2 M1)Al Cache Logic.I).
Qed.
End QbFC.
Module QbFD.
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
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qd2.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw QbG QcP Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QcJ QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg Qd2.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab QaC QbU QcP QbG Qcy.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSM QSo QaP QTq QSP QSI QSC Qxr QaT QDN QOm Qu3 QTH QTI QjN QCF QRz Qazs Qazr QP6 Qat Qbi Qv8 Qng QaE.
Import QTx QWB QSD QAI Qau Qb0n QkJ Qb9b QSf Qb9c Qb5O Qazt Qb0m QwB Qcf QcF.
Local Opaque Yi guestAst evaluate.
Section CacheKeep.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64) (rn:word 64)(prior L:list table_instance)(hp:word 64)(old fresh warm:list table_instance)(stop:word 64).
Let G:=L++(old++fresh)++warm.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis W:Yet0 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm.
Hypothesis Pt:Yn t stop.
Hypothesis At:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs").
Hypothesis Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Hypothesis Kj:FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Hypothesis Kl:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal").
Hypothesis Kc:FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap").
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall b len x,Yet1 bs tx log fence first G b len ->YC b len x ->memory t x=memory s x.
Lemma YfYW b len:Yet1 bs tx log fence first G b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
intros[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&Iq&Sg)]]]].
- exact(Bnd bs 80 ltac:(unfold YS,Yaj,YdF,YbC;left;left;left;split;reflexivity)).
- exact(Bnd tx 72 ltac:(unfold YS,Yaj,YdF,YbC;left;right;split;reflexivity)).
- exact(Bnd fence(w2n first-w2n fence)ltac:(unfold YS,Yaj,YdF,YbC;right;split;reflexivity)).
- exact(Bnd log YP ltac:(unfold YS,Yaj,YdF,YbC,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity)).
- destruct(proj1(proj1 Gr q Iq))as(Bq&Wq&Wide&Rep);exact(YcI s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
Lemma YfYX:Yet0 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop old fresh warm.
Proof.
pose proof W as(N&Cap&D&Tg&Lay&O&E&Cv).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(KG:forall q b len x,List.In q G ->YV q b len ->YC b len x ->memory t x=memory s x).
{ intros q b len x Iq Sg C;exact(Keep b len x(or_intror(or_intror(or_intror(or_intror(ex_intro _ q(conj Iq Sg))))))C). }
assert(Kfix:forall b len x,((b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/(b=log/\len=YP)) ->YC b len x ->memory t x=memory s x).
{ intros b len x Rg C;apply(Keep b len x);[|exact C].
destruct Rg as[E0|[E0|[E0|E0]]];[left;exact E0|right;left;exact E0|right;right;left;exact E0|right;right;right;left;exact E0]. }
destruct(Yet2 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L stop Lay Gr Ne Pt At Span Gbs Gts Dom Byt ltac:(intros b len x Rg C;destruct Rg as[E0|[E0|[E0|(q&Iq&Sg)]]]; [exact(Kfix b len x(or_introl E0)C)|exact(Kfix b len x(or_intror(or_introl E0))C)|exact(Kfix b len x(or_intror(or_intror(or_introl E0)))C)|exact(KG q b len x Iq Sg C)]))as(Lay' &E').
apply(Yet3 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp stop prior L H Pt At Span Dom Byt)with(rn:=rn)(o2:=old)(f2:=fresh)(w2:=warm); [| | |exact N|exact Cap|exact D|exact Tg|exact(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))|exact O|exact Cv|exact Lay'|exact E' |exact Kj|exact Kl|exact Kc|exact Gbs|exact Gts|exact Before|exact After].
- intros a[C|[C|[C|C]]].
+exact(Kfix bs 80 a(or_introl(conj eq_refl eq_refl))C).
+exact(Kfix tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C).
+apply(Kfix fence(w2n first-w2n fence)a(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YC in*;lia.
+exact(Kfix log YP a(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))C).
- intros off q b len a Io Gc Trq Sg C.
apply(KG q b len a);[apply in_or_app;right;exact(Yebk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off q Lay ltac:(cbn in Io|-*;tauto)Gc(proj1 Trq))|exact Sg|exact C].
- intros outer rws q b len a Reg Id Dir Iq Sg C.
pose proof Dir as(_&Slot&_&_&H0&_&_&_&Sd&_).
pose proof(Ydf s hp _ H H0)as E0;subst.
destruct Sd as(TrO&_&Rws&_).
destruct Iq as[->|Iq].
+apply(KG outer b len a);[apply in_or_app;right;exact(Yebk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO))|exact Sg|exact C].
+destruct(Rws q Iq)as(Trq& (Wq&_) &_&_).
assert(Rgq:Ygu prior(Yq q))by(apply Reg;exists q;auto).
destruct(Cv _ Rgq)as(q' &Iq' &Eq').
assert(Iq'G:List.In q' G)by(apply in_or_app;left;exact Iq').
pose proof(Ya9 s hp hp q q'(proj1 Trq)(proj1(proj1 Gr q' Iq'G))(eq_sym Eq'))as Eqq;subst q'.
exact(KG q b len a Iq'G Sg C).
Qed.
End CacheKeep.
Fixpoint dcone_of(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>dcone_of k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qcf.callees(YoE f))a)acc acc)end.
  End QbFD.
Module QbFE.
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
Import Qbs ProtectedGlobal.
Import Qaj Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL Qbc Qaj QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb Qbc QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab.
Import QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSM Qaj QSo QaP QTq QSP QSI QSC QaT QDN QOm Qu3 QTH QTI QjN QCF QRz Qazs Qazr QP6 Qv8.
Import QTx QWB QSD QAI Qau Qb0n QkJ Qb9b Qct QSf Qb9c Qb5O Qazt Qb0m QbFD Qa8.
Local Opaque Yi guestAst evaluate.
Lemma cache_transfer {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Yb0 x hp ws item ->Yb0 y hp ws item.
Proof.
intros E D B(Binding& (Domain&WordAt) &Size&Older&Ready).
pose proof(f_equal fst E)as Mm;pose proof(f_equal snd E)as Gg;cbn in Mm,Gg.
split;[rewrite Gg;exact Binding|split].
- split;[rewrite D;exact Domain|unfold Yl in*;rewrite Mm;exact WordAt].
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf8 x y hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)Width eq_refl D B _).
intros b len a _ _;rewrite Mm;reflexivity.
Qed.
Import FirstDirectRows Qaj Qi7 QcF.
Lemma ws_slot_eval {F}(e:state 64 F)hp ws item:Yb0 e hp ws item ->eval e(panLang.Load One(Op asm.Add[Var Global(strlit "ws");panLang.Const(n2w 32)]))=Some(ValWord(Yq item)).
Proof.
intros(Binding& (Domain&WordAt) &_).
cbn. rewrite Binding. cbn.
assert(Z:(n2w 32+n2w 0)%w=(n2w 32:word 64))by(vm_compute;reflexivity). rewrite Z.
unfold Yl in WordAt. destruct(classical_dec _)as[_|No];[rewrite WordAt;reflexivity|exfalso;exact(No Domain)].
Qed.
Example trie_tables:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)) /\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)) /\ arithmetic_reader 8(strlit "htab_get")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
End QbFE.
Module QcD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QZ QT Qag QU Qav QbFE Qaa QQ Qaj QsM QaK QN Qat Qau QrE Qoq Qae Qa8 Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Definition Yoo ws item b n:= (b=ws/\n=40) \/YV item b n.
Definition Yaz {F}(s:state 64 F)ws item:=exists hp,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ sourceBase<=w2n ws/\Yb0 s hp ws item.
Lemma Yp3 {F}(s t:state 64 F)ws item:Yaz s ws item ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yaz t ws item.
Proof.
intros(hp&H&A&Cap&Low&Ready)E D B.
exists hp;split;[unfold Yn;rewrite(f_equal snd E:globals t=globals s);exact H|].
exact(conj A(conj Cap(conj Low(cache_transfer s t hp ws item E D B Ready)))).
Qed.
Lemma YlI {F}(s:state 64 F)hp ws item:sourceBase<=w2n ws ->Yb0 s hp ws item ->forall b len,Yoo ws item b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Low(_&_&_&Earlier&Base&Width&Wide&Contents).
pose proof(YhM s hp _ _ _ _ Contents Base Wide)as Bounds.
intros b len[(-> & ->)|Seg];[|exact(Bounds b len Seg)].
destruct(Bounds(Yq item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Room).
unfold sourceBase in Low;lia.
Qed.
Lemma YiZ {F}(s t:state 64 F)hp stop ws item:Yb0 s hp ws item ->w2n hp<=w2n stop ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,Yoo ws item b len ->YC b len a ->memory t a=memory s a) ->Yb0 t stop ws item.
Proof.
intros(Binding& (Domain&WordAt) &Size&Older&Base&Width&Wide&Contents)Grow G D B Keep.
split;[now rewrite G|split].
- split;[now rewrite D|unfold Yl in*;rewrite(Keep ws 40 _(or_introl(conj eq_refl eq_refl)));[exact WordAt|]].
unfold YC;rewrite Yo by(pose proof(w2n_lt(Yq item));lia);lia.
- split;[exact Size|split;[exact Older|]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yf8 s t hp stop _ _ _(table_lanes item)_ Contents Grow Width eq_refl D B _).
intros b len a Seg C;exact(Keep b len a(or_intror Seg)C).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")Ynv(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfYY {F}(s t:state 64 F)hp ws item r key value ret:Yaz s ws item ->Yn s hp ->Ybi s hp r ->Yav(Yoo ws item)r ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yaz t ws item.
Proof.
intros(h&H&A&Cap&Low&Cache)Ptr Ready Apart M T K V Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YpX s t hp ret M Ptr A Cap Run)as(_&stop&P&Al&Grow&Lim).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|split;[exact Low|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiZ s t hp stop ws item Cache Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a R C;destruct(YlI s hp ws item Low Cache b len R)as(L&Size&Fit).
exact(Yla s t hp r key value ret Ready Ptr Cap M T K V Run b len a L Size Fit(proj1(YfK _ _)Apart b len R)C).
Qed.
End QcD.
Module QbFF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qex Qdu.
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
Import Qbs ProtectedGlobal.
Import Qdu.
Section Restore.
Context {F:Type}(P:state 64 F->Prop).
Hypothesis transport:forall(s t:state 64 F),memory t=memory s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(List.map strlit["cur_cont";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->P s ->P t.
End Restore.
End QbFF.
Module QbFG.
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
Import QT QN QJ QU Qad QcF QmE Qa8 Qko Qbi QaK Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfYZ {F}(s t:state 64 F)hp row ret a:Ybi s hp row ->w2n hp<=w2n Yy ->panSem.code s=Yi ->Ya s(strlit "t")(Yq row) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Limit C T Run High;apply(YwH s t row hp ret Ready C T Run).
intros(b&n&Seg&L&H);destruct Ready as(Base&Width&Wide&Contents).
pose proof(YcI s hp _ _ _ _ Contents Base Wide b n Seg)as(_&_&Bound);lia.
Qed.
End QbFG.
Module QbFH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QbFG Qb0R QU QaE QQ Qac Qab QJ QDq QHU QaK QVo Qau QaT Qa0.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Lemma YfYa {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros V Visit Run a High.
destruct(YeVG root start s t bs pl rows n bo arr tx log builder msg fence first tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(en&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&Older).
destruct(Yz3 en bs pl rows n bo arr tx log builder msg fence first spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YM2 en last hp row key value v Ready Hp Hi(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
Lemma YfYb {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Visit Run a High.
destruct(Yeav root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&Older)].
- exact(f_equal(fun z=>fst z a)Early).
- destruct(Yz3 en bs pl rows n bo arr tx log builder msg fence first spec tab Live Member(eq_trans(Old _(transaction_field_fits spec Member))Field))as(hp&row&Hp&Hi&Address&_&Ready&_).
subst tab;change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YfYZ en last hp row v a Ready Hi(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Older a High).
Qed.
End QbFH.
Module QbFI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFH Qv8 QL7 FirstDirectRows QgY QyK Qko QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example journal_parameters:sget(Qko.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qko.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qko.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfYc {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:YeVY u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run.
destruct(YeVT u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(Yha u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVV)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(YfYa _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVW)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(YfYb _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run).
Qed.
End QbFI.
Module QbFJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFI Qv8 SiteTracker Qaq QdK QfO QaU Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfYd {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(YeVa e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeY g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcN u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YfYc u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret Owner Before After Kind Enter Run).
Qed.
End QbFJ.
Module QbFK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import QbFJ Qw5 QaA QanD QaB.
Import ListNotations.
Lemma Yxv {F} root(e s t:state 64 F)k sh f args q ret:lreach root e(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists b ls rt val z last,QJ.entry_call s f args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ lreach root e q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcU s last k.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:D;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Run;injection E as<- <-.
assert(En:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact En|split;[exact Body|]].
split;[eapply lrs;[exact L|eapply l_cont;eassumption]|auto].
Qed.
Definition YBq:=Yh guestFn_set_transient_storage.
Definition YfYe {F}(e:state 64 F):=forall u t g args ret,lreach YBq e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory u a.
Lemma YfYf {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->YfYe e.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Call))). }
exact(YfYd e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I).
Qed.
End QbFK.
Module QbFL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qw5 QaA QanD.
Import ListNotations.
Import QbFK Qac QavU QOW Qec Qad QDq QgY QyK QE9 FirstDirectRows Qao Qb0 Qas.
Local Example mark_shapes:sget(Qko.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qko.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfYg {F}(x z:state 64 F)args b ls rt v lo buf:mapped x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock x))lo buf ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M En(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&o&row&tab&R&Member&Slot&T&_)Run.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw5.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct(YeEG _ bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)as(hp&r&H&Limit& <- &Ready&_).
exact(YM2 _ z hp r key value v Ready H Limit M T K V Run).
Qed.
  Lemma YfYh {F}(s t:state 64 F)sk inputs args tail ret lo buf:let call:=panLang.Call(Some(None,None))(strlit "htab_set")args in let root:=DecCall(strlit "k")One(strlit "sk_make")inputs(Seq call tail)in mapped s ->FLOOKUP(globals s)sk_key=Some(ValWord sk) ->w2n sk+52<=scratchStart -> (forall x b ls rt,lreach root s call x ->QJ.entry_call x(strlit "htab_set")args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock x))lo buf) ->evaluate(root,s)=(Some(panSem.Return ret),t) ->exists mid last,lreach root s tail mid/\evaluate(tail,mid)=(Some(panSem.Return ret),last) /\ memory t=memory last/\ (forall a,scratchStart<=w2n a ->memory mid a=memory s a).
Proof.
intros call root M Sk Fit Ready Run.
destruct(Yxv root s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCg)as ->.
destruct(YjT(set_locals ls(dec_clock s))z sk v(proj1 M)Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Body)as(_&Words).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|]]].
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
assert(Enter:QJ.entry_call x(strlit "htab_set")args b2 ls2 rt2).
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Mark))). }
intros a High;exact(eq_trans(YfYg x y args b2 ls2 rt2 rv lo buf Mx Enter(Ready _ _ _ _ Site Enter)E a High) (Words a(or_intror(N.le_trans _ _ _ Fit High)))).
Qed.
Theorem YfYi {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->Ybh s ev msg ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->evaluate(Yh guestFn_warm_storage_key,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M R Ev Fr Links Sk Order Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(YfYh s t _ _ _ _ ret(builder_base builder)(YqX builder tx)M Sk Fit ltac:(intros x b ls rt Site En;exact(YeW8 s x _ _ _ b ls rt ev bs pl rows n bo arr tx log builder msg fence first _ _ M R Ev Fr Links Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&_&End&Same&High).
rewrite Same,(proj1(YeWv _ _ _ _ End));exact High.
Qed.
End QbFL.
Module QbFM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qv8 SiteTracker Qaq QdK QfO Qay Qby Qa9 Qko QJ QT QQ QaK QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qw5.
Import ListNotations.
Import Qac Qad FirstDirectRows Qao Qas.
Import Qaj QbFL QbCC Qdu QfM Qbc.
Definition YfV:=Yh guestFn_get_storage.
Definition YCE:prog 64:=match YfV with|DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Definition YfYj f:=f=strlit "record_pre_state_read" \/f=strlit "ws_get_storage".
Definition YfYk f:=arithmetic_reader 8 f||bool_decide(f=strlit "record_pre_state_read") ||bool_decide(f=strlit "ws_get_storage").
Example storage_read_checked:Ye8 Yqd YfYk YCE=true.
Proof. vm_compute;reflexivity. Qed.
  Definition storage_read_frames {F}(s:state 64 F) (floor:N):=forall site x f args b ls rt z v,lreach YfV s site x ->YN site f args ->YfYj f ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,floor<=w2n a ->memory z a=memory x a.
Lemma YfYl {F}(s mid last:state 64 F)floor ret:mapped s ->storage_read_frames s floor ->lreach YfV s YCE mid ->evaluate(YCE,mid)=(Some(panSem.Return ret),last) ->forall a,floor<=w2n a ->memory last a=memory mid a.
Proof.
intros M Frames Reach Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Reach))as Mm.
set(P:=fun x:state 64 F=>forall a,floor<=w2n a ->memory x a=memory mid a).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(YfHm YCE mid P Same YfYk _ Mm storage_read_checked _ last(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z At H En Body Flow a High.
assert(Full:lreach YfV s site x).
{ clear -Reach At;induction At;[exact Reach|eapply lrs;eassumption]. }
pose proof(Ydb _ _ _ _(proj1 M)Full)as C.
unfold YfYk in Allowed.
assert(Cases:arithmetic_reader 8 f=true \/YfYj f).
{ apply orb_true_iff in Allowed as[A|A];[apply orb_true_iff in A as[A|A];[now left|right;left]|right;right];now apply bool_decide_spec in A. }
rewrite<-(H a High).
destruct Cases as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- assert(Quiet:YeY f=true)by(destruct Writer as[->| ->];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
exact(Frames site x f args b ls rt z v Full Here Writer En Body a High).
Qed.
Theorem YfYm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=floor ->storage_read_frames s floor ->evaluate(YfV,s)=(Some(panSem.Return ret),t) ->forall a,floor<=w2n a ->memory t a=memory s a.
Proof.
intros M R Sk Order Low Frames Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(YfYh s t _ _ _ _ ret(builder_base builder)(YqX builder tx)M Sk Fit ltac:(intros x b ls rt Site En;exact(YeVr s x _ _ _ b ls rt bs pl rows n bo arr tx log builder msg fence first _ _ M R Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)En))Run)as(mid&last&Site&End&Same&High).
intros a A;rewrite Same,(YfYl s mid last floor ret M Frames Site End a A).
exact(High a(N.le_trans _ _ _ Low A)).
Qed.
End QbFM.
Module Q0s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qbc QcD QbFM Qbl QZ QT QU Qi7 Qec FirstDirectRows Qb9a QCF Qw5 Qaa QgY QeG QQ Qa9 Qbb Qac Qkm Qko Qaq Qaj QoL QsM QjN Qbi QaK QN Qat Qau QrE QyK SiteTracker Qay Qby QaT Qae Qgb QbC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Section Cache.
Variables(ws:word 64)(item:table_instance).
Definition YfYn old fresh:=forall r,List.In r(old++fresh) ->Yav(Yoo ws item)r.
Definition YfYo {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yaz s ws item/\ exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ YfYn old fresh.
Definition YfYp {F}(s:state 64 F):=Yaz s ws item/\ exists hp bs q,Yav(Yoo ws item)q/\Yn s hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\ Yl s bs 72=Word(Yq q) /\table_stride q=24/\Ybi s hp q.
Lemma YfYq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:YfYo s bs pl rows n bo arr tx log builder msg fence first ->Yl s tx 24=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfYp t.
Proof.
intros(Cache&hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep)Slot M T K V Run.
destruct(Ybq _ _ _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_&Str).
destruct(Ybq _ _ _ _(Build_record_table 24 52 56 32)Tx ltac:(right;right;now left))as(us&r&vs&Er& (_&Cell) &_).
change(Yl s tx 24=Word(Yq r))in Cell;rewrite Cell in Slot;injection Slot as<-.
change(Yl s bs 72=Word(Yq q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:Yq r<>Yq q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite<-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready&Apart).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
destruct(YpX s t hp ret M H Al Lim Run)as(Keys&stop&P&_&Grow&Cap).
split;[exact(YfYY s t hp ws item r key value ret Cache H Ready(Sep r(in_or_app _ _ _(or_intror Ir)))M T K V Run)|].
exists stop,bs,q;split;[exact(Sep q(in_or_app _ _ _(or_introl Iq)))|].
split;[exact P|split;[exact Cap|]].
split;[rewrite(Keys _(or_introl eq_refl:List.In(strlit "bs")YxW));exact Bs|].
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A&B&C).
unfold Yl in*;rewrite(Keep bs 80 _ A B C(proj1(YfK _ _)Apart bs 80 Own));[exact Field|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yma s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(YcI s hp _ _ _ _ Rep Low Wide base len Seg)as(L&Len&Top).
exact(Keep base len cell L Len Top(proj1(YfK _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.
Local Example mark_shapes:sget(Qko.params(strlit "htab_set"))(strlit "key")=Some One/\ sget(Qko.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfYr {F}(s t:state 64 F):YfYp s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YfYp t.
Proof.
intros(Cache&hp&bs&q&Sep&H&L&B&G&Str&Low&Width&Wide&Rep)Mem Gl D End.
split;[apply(Yp3 s t ws item Cache);[unfold Yx;now rewrite Mem,Gl|exact D|exact End]|].
exists hp,bs,q;split;[exact Sep|];unfold Yn,Yl in*;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma s t hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str D End _).
intros;now rewrite Mem.
Qed.
Lemma YfYs {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped x ->YfYo x bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yf3V,x)=(None,z) ->YfYp z.
Proof.
intros M R Run.
pose proof R as(Cache&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ts&_).
destruct(call_none _ _ x z Run)as(b&ls&rt&v&y&En&Body& ->).
destruct(YeVm x _(strlit "ts")tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab&T&Slot).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw5.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
assert(R':YfYo(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(Yp3 x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)|].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Cap&_).
exact(YrW x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout P Al(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
refine(YfYr y(set_locals(locals x)y) (YfYq(set_locals ls(dec_clock x))y bs pl rows n bo arr tx log builder msg fence first tab key value v R' Slot M T K V Body)eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma YfYt {F}(x z:state 64 F)v:mapped x ->YfYp x ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->Yaz z ws item.
Proof.
intros M(Cache&hp&bs&q&Sep&H&L&Bs&Cell&Str&Ready)Run.
cbn[Yh guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Mark&End).
destruct(YeWv _ _ _ _ End)as(Mem&Gl&Dom&Byte&_).
apply(Yp3 mid z ws item);[|unfold Yx;now rewrite Mem,Gl|exact Dom|exact Byte].
destruct(call_none _ _ x mid Mark)as(b&ls&rt&rv&y&En&Body& ->).
destruct(YeVm x _(strlit "bs")bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab&T&Slot).
rewrite Cell in Slot;injection Slot as<-.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En Qw5.YeWu)as ->.
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
destruct(So _ _(proj1 mark_shapes))as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _(proj2 mark_shapes))as([[value]| |] &V&Shv);try discriminate Shv.
destruct Ready as(Low&Width&Wide&Rep).
assert(R:Ybi(set_locals ls(dec_clock x))hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma x(set_locals ls(dec_clock x))hp hp _ _ _ 3 _ Rep(N.le_refl _)Width Str eq_refl eq_refl _).
intros;reflexivity. }
refine(Yp3 y(set_locals(locals x)y)ws item _ eq_refl eq_refl eq_refl).
exact(YfYY(set_locals ls(dec_clock x))y hp ws item q key value rv(Yp3 x(set_locals ls(dec_clock x))ws item Cache eq_refl eq_refl eq_refl)H R Sep M T K V Body).
Qed.
Lemma YfYu {F}(x y:state 64 F)p:code x=Yi ->YfYp x ->Ymw(arithmetic_reader 8)p=true ->evaluate(p,x)=(None,y) ->code y=Yi/\YfYp y.
Proof.
intros C Ready Check Run.
pose proof(Ygp _(Yb3 8)p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(YfYr x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
Lemma YfYv {F}(x y:state 64 F)dst args:code x=Yi ->YfYp x ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->code y=Yi/\YfYp y.
Proof.
intros C Ready Run.
destruct(Yql _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&A&L&E& ->).
rewrite C in L.
pose proof(Yb3 8(strlit "stor_lookup")ltac:(vm_compute;reflexivity)vs pc ls sh L(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(YfYr x(set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.
End Cache.
Definition YfYw ws item bs:=forall b len,Yoo ws item b len ->YU b len(YD bs)64.
Lemma YfYx {F}(x y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first:YfYo ws item x bs pl rows n bo arr tx log builder msg fence first ->YfYw ws item bs ->Yal bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdV x y(w2n(YD bs))52 ->YfYo ws item y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &hp&old&fresh&warm&Layout&Sep)Clear(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(YiZ x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YC,YU in*;apply W;lia.
- exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(YrW x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YC in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YU in Away;lia.
Qed.
Theorem YfYy {F}(s y:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first p args:mapped s ->YfYw ws item bs ->YfYo ws item s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach YfV s p y ->YN p(strlit "ws_get_storage")args ->Yaz y ws item.
Proof.
intros M Clear R Sk Order L Here.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as My.
cbn[YfV Yh guestFn_get_storage body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b&ls&rt&v&z&En&Body&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YCg)as ->.
destruct(YjT(set_locals ls(dec_clock s))z(YD bs)v(proj1 M)Sk ltac:(pose proof(w2n_lt tx);destruct Order;lia)Body)as(Gkey&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dkey&_&Bkey&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(YfYx s x ws item bs pl rows n bo arr tx log builder msg fence first R Clear Order Gkey Dkey Bkey Words)as Rx.
assert(Mx:mapped x)by exact(YI _ _ _ _ Body M).
apply YeE in L;destruct L as[[E0 _]|[L|(u&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YkU;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(YfYs ws item x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(YI _ _ _ _ Mark Mx))as Cu.
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Body2&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(FirstDirectRows.reader_entry u z2(strlit "stor_lookup")_ _ _ _ _ Cu ltac:(vm_compute;reflexivity)En2 Body2)as(Me&Gl&D&B&C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(YfYr ws item u x2 U Me Gl D B)as U2.
change(code x2=Yi)in C.
do 3(apply YeE in L;destruct L as[[E0 _]|[L|(next&Run&L)]]; [rewrite E0 in Here;contradiction|exfalso;eapply YkU;[|exact L|exact Here];vm_compute;reflexivity|match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(YfYv ws item _ _ _ _ C U2 Run)as(C' &U') |evaluate(?prog,_)=_=>destruct(YfYu ws item _ _ prog C U2 ltac:(vm_compute;reflexivity)Run)as(C' &U')end;clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
apply YeE in L;destruct L as[[E0 _]|[L|(after&Mark2&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YkU;[|exact L|exact Here];vm_compute;reflexivity. }
apply Ygc in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply YkU;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(call_none _ _ x2 after Mark2)as(b3&ls3&rt3&rv&fin&En3&E& ->).
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En3 Fn)as ->.
assert(M2:mapped x2).
{ split;[exact C|].
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_).
exact(eq_trans(eq_sym(Dom:memaddrs fin=memaddrs x2))(proj2 My)). }
refine(Yp3 fin(set_locals(locals x2)fin)ws item _ eq_refl eq_refl eq_refl).
exact(YfYt ws item(set_locals ls3(dec_clock x2))fin rv M2(YfYr ws item x2(set_locals ls3(dec_clock x2))U2 eq_refl eq_refl eq_refl eq_refl)E).
Qed.
End Q0s.
Module Qjo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Q0s QcD Qbl Qdi QT QU QeG QQ Qa9 Qbh QST QoL QsM Qb8c Qbi QaK QN Qat Qau QrE Qay Qae QbC Qa0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
  Theorem YfYz {F}(s t:state 64 F)ws item bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yaz s ws item ->YfYn ws item old fresh ->List.In r warm ->Yav(Yoo ws item)r ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YfYo ws item t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds)Cache Sep In Apart M T K V Run Post.
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(Items r R)as(Ready&Regions).
split;[exact(YfYY s t hp ws item r key value ret Cache H Ready Apart M T K V Run)|].
destruct Post as(stop&olds&freshs&warms&Layout).
pose proof Layout as(P&_&_&_&_&_&_&_&_&_&Bl' &Tx' &_&Gr&_).
exists stop,olds,freshs,warms;split;[exact Layout|].
destruct(YpX s t hp ret M H Al Lim Run)as(_&stop' &Pt&_&Grow&_).
unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as Keep.
assert(Words:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len O a C;destruct(Bounds b len O)as(L&Size&Fit).
exact(Keep b len a L Size Fit(proj1(YfK _ _)Regions b len O)C). }
assert(Ready':forall q,List.In q(old++fresh) ->Ybi t stop q).
{ intros q I.
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
destruct(Items q Q)as((Low&Width&Wide&Rep) &_).
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(Yma s t hp stop _ _ _(table_lanes q)_ Rep Grow Width eq_refl D B _).
intros b len cell S C.
destruct(YcI s hp _ _ _ _ Rep Low Wide b len S)as(L&Len&Top).
assert(Ne:Yq r<>Yq q)by(intro Eq;exact(Yf0a _ _ q r ND I In(eq_sym Eq))).
exact(Keep b len cell L Len Top(proj1(YfK _ _)(Pairs r q R Q Ne)b len S)C). }
assert(Bl2:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words bs 80 ltac:(left;left;left;auto))]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tx2:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|exact(Words tx 72 ltac:(left;right;auto))]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Final:forall q,List.In q(olds++freshs) ->Ybi t stop q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
rewrite<-(Ywq t stop stop bs _ old olds Bl2 Bl' (fun q I=>Ready' q(in_or_app _ _ _(or_introl I)))(fun q I=>Final q(in_or_app _ _ _(or_introl I)))).
rewrite<-(Ywq t stop stop tx _ fresh freshs Tx2 Tx' (fun q I=>Ready' q(in_or_app _ _ _(or_intror I)))(fun q I=>Final q(in_or_app _ _ _(or_intror I)))).
exact Sep.
Qed.
Definition YbS {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:=Yaz s ws item/\YfYw ws item bs/\ (forall b len,Yoo ws item b len ->YU b len kb 32) /\ exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ (forall r,List.In r((old++fresh)++warm) ->Yav(Yoo ws item)r).
Lemma YfZ0 {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YfYo ws item s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(L&_&_&hp&old&fresh&warm&R&A).
split;[exact L|exists hp,old,fresh,warm;split;[exact R|]].
intros q I;apply A;apply in_or_app;now left.
Qed.
Lemma YfZ1 {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a) ->YbS y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Buf&hp&old&fresh&warm&Layout&Sep)K88 Fit(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(YiZ x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);specialize(Buf b len R).
destruct(YlI x h ws item Low Ready b len R)as(_&_&End).
unfold YC,YU in*;apply W;lia.
- split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(YrW x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a Cell;pose proof(Yt4 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)as End.
destruct Cell as[C|[C|[C|(r&b&len&I&S&C)]]];unfold YC in C;try solve[apply W;lia].
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away.
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early S)as Before.
unfold YU in Away,Before;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia.
Qed.
End Qjo.
Module QbFN.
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
Import SourceSemantics Parameters.
Import asm.
Import QzJ Qvx Qxr Qau.
Open Scope N_scope.
  Lemma YfZ2 prior(L:list table_instance):exists keep,forall q,List.In q keep<->List.In q L/\Ygu prior(Yq q).
Proof.
induction L as[|q L[keep IH]].
- exists nil;cbn;tauto.
- destruct(classic(Ygu prior(Yq q)))as[H|H].
+exists(q::keep)%list;intro r;cbn;rewrite IH;split.
*intros[<-|R];tauto.
*tauto.
+exists keep;intro r;rewrite IH;cbn;split;[tauto|].
intros([<-|I] &R);tauto.
Qed.
Lemma YfZ3 {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yke s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists L,YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L/\ (forall q,List.In q L ->lo<=w2n(Yq q) /\ exists prior,Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior/\ Ygu prior(Yq q)).
Proof.
intros(prior&State&Floor).
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(YfZ2 prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;apply I in InL as(_&R);split;[exact(Floor _ R)|exists prior;auto]. }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
End QbFN.
Module QbFO.
Import QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import Qhp QhG QcX QlU.
Import alignment.
Import Qj9 Qhp QhG Qat QaK QgT Qb9m QrE.
Local Opaque guestAst Yi evaluate.
Import QC3 Qda QaS Qb9k.
Theorem YfZ4 {scope:prog 64} input ctxt s0 k sys en st last target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->Yam st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Low End Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(Yqm _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(m&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycs st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yj m));rewrite Entry;exact Ms).
pose proof(Yf43 m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia))as MarkHigh.
destruct(Yf47 m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k YxW ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(YcvV input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner&nib&B&Nib&Nlo).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Lim&BsFit&TxFit&F0&F1&First&BG&_).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as<-.
pose proof(YaP _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(Initial:YaK(w2n first)(globals m)).
{ exists hp;split;[change(Yn(Yj m)hp);rewrite Entry;exact Hp|lia]. }
destruct(Ypr _(YsV(w2n first))_(YbW7(w2n first)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)m fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as All.
assert(W:memory done_ addr=memory before addr).
{ apply(YkF before done_ addr rv(YJ _ _(proj1 M)_ _ All));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ h nib addr lower rv D All Hb Fit);assumption||lia. }
change(memory(Yj last)addr=memory(Yj st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yj before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End QbFO.
Module QbFP.
Import Qai.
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
Import QQ Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QeF.
Import alignment.
Import Qbk Qao QaK QgT QQf.
Local Opaque guestAst Yi evaluate.
Import Q9a Qajb QbFO.
Theorem YfZ5 {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YnI(Yh guestFn_get_account_optional))after ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Low End Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
pose proof(YdcL mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia))as H1.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(YdcL m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia))as H2.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YfZ4 input ctxt s0 k sys en z last target v addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Low End Floor U P Time Read)as Hb.
rewrite<-H1;change(memory(Yj result)addr=memory(Yj after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End QbFP.
Module QbFQ.
Import Qai.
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
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QeF.
Import alignment.
Import Qa9 Qbk Qao Qay Qxx QtD QgT QTC QQf Qg2 Q3Y QRg Q1u QR0 QajK Qeh QajJ Qgo.
Local Opaque guestAst Yi evaluate.
Import QajP QajK QajJ.
Theorem YfZ6 {scope:prog 64} input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys scope ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YD bs in Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Yem ex bs tx target ->Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Ygb after tx buf ->reached scope ex(YnI(Yh guestFn_get_account_optional))after ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->Yd7 result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Yda2 mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y43 ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y9h mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yoa ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yda2 m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y43 after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y42 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y9h m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yoa after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbs input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydaf true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLL true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydab mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YEZ ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj(Ydbl false after tx target Aa)(Ydbm after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydaf false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLL false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y42 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydab m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YEZ after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbn input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
}
Qed.
End QbFQ.
Module QbFR.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QY Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import Qhp QhG QcX QlU.
Import alignment.
Import Qhp QhG Qjm Qfk Qbu Qbi QcN Qao Q6d.
Theorem YfZ7 {scope:prog 64} input ctxt s0 k sys dispatch en last lower bs child hp sp a b rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yn en hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->Yfs en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yfs last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Sp Cap(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys W)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yq r) ->YaR en hp r ->YaR last hp r).
{ intros r Low R;apply(YeU en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base&Width&Wide&Rep) &_).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Lay&_).
pose proof Lay as((HR&NR&OR) &KL&KN&_).
intros base len addr Seg(Lo&Hi);pose proof(YcI en hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YkF en last addr rv(YJ _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->Y8(memory last)child f=Y8(memory en)child f).
{ intros f Fld;unfold Y8;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base&Width&Wide&Rep) &_).
destruct(YcI en hp _ _ _ _ Rep Base Wide(Yq a)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
apply(YdyZ input ctxt s0 k en last rv nib _ hp sp lower D Root High Heap Limit Sp);[|exact U|exact P|exact Time|exact Nib|change(w2n hp<=scratchStart)in Limit;lia|exact Run].
destruct Fr as(Low&End&_);change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia. }
unfold Yfs;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbFR.
Module QbFS.
Import QaV Qai.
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
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import QcX.
Import alignment.
Import Qj9 QaK QgT Qb9m QrE.
Local Opaque guestAst Yi evaluate.
Import QC3 Qda QaS QxH Qajc QAs Qjm Qb0 Qao QbFR.
Theorem YfZ8 {scope:prog 64} input ctxt s0 k sys dispatch st last target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch block_lookup_tail st ->Yam st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Yfs st floor child a b ->Ybh st child msg ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->exists next,Yfs last next child a b.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Fr Rows Links LA LB Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Active)Site)as Ms.
destruct(Yqm _ _ st last target rv Site(proj1 Ms)Key Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&K&Mark&Next&_&AtW&Read&Exit)].
- exists floor;exact(Yi2 st last _ _ _ _ Eq Rows).
- pose proof(Ycs st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yox st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
destruct(YFH en bs pl rows n bo arr tx log builder msg fence first child floor a b Re(Yi2 st en _ _ _ _ Entry Rows)(proj1 Le)(proj2 Le))as(hp&Hp&Al&Hi&Reb).
pose proof(YdBX en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Re Hp Fr Reb(proj1 Le)(proj2 Le)K Mark)as Rf.
assert(Initial:YaK(w2n hp)(globals en))by(exists hp;exact(conj Hp(conj(N.le_refl _)Hi))).
destruct(Ypr _(YsV(w2n hp))_(YbW7(w2n hp)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)en fin _ Me Initial Mark Logic.I)as(h&H&Bound&Fit).
assert(Hb:Yn before h)by(change(Yn(Yj before)h);rewrite Next;exact H).
destruct(Yf47 en fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl&_).
assert(G:forall k,List.In k YxW ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yj before))key=FLOOKUP(globals(Yj st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BG&_).
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold YxW;cbn[List.map List.In];tauto]).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Active AtW))as Time;rewrite Read in Time;cbn[snd]in Time.
pose proof(YfZ7 input ctxt s0 k sys dispatch before done_ lower bs child h sp a b rv D Sys Active AtW U P(eq_trans(G _(or_introl eq_refl))BG)Hb Fit Floor LA LB Fr S Cap(Yi2 fin before _ _ _ _ Next(YdcM fin hp h child a b Rf Bound))Read ltac:(lia))as Done.
exists h;exact(Yi2 done_ last _ _ _ _ Exit Done).
Qed.
End QbFS.
Module QbFT.
Import Qai.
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
Import QQ Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import QeF.
Import alignment.
Import Qbk Qao Qjm Qb0 QAs QxH QaK QgT QQf QajT QrE.
Local Opaque guestAst Yi evaluate.
Import Q9a QxH Qajc QAs Qjm Qb0 Qao QbFS.
Theorem YfZ9 {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en(YnI(Yh guestFn_get_account_optional))after ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->mapped mark ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->YH child ->Ybh mark child msg ->Yfs mark floor child a b ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->exists next,Yfs result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra&Next).
destruct(YFH mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(h&H&Al&Lim&Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(YdBW mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0(proj1 Links)(proj2 Links)(or_introl eq_refl)Key Mark)as RowA.
pose proof(YdcO mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R(or_introl eq_refl)M Key Mark Fr Links)as LinkA.
pose proof(Ydbx mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")YxW)by(unfold YxW;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- exists h;exact(Yi2 after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz&_).
pose proof(Yox after m _ _(f_equal(@memory _ _)Fm)LinkA)as Lm.
destruct(YFH m bs pl rows n bo arr tx log builder msg fence first child h a b Rm(Yi2 after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm&Hm&Am&Fitm&Rm').
pose proof(YdBW m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl)K2 Write)as RowZ.
pose proof(YdcO m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm(or_introl eq_refl)M2 K2 Write Fr Lm)as Lz.
pose proof(Ydbx m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yj m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
destruct(YfZ8 input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next&RowsT).
exists next;exact(Yi2 last result _ _ _ _ Final RowsT).
Qed.
End QbFT.
Module Qlb.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QeG QUD QvW Qat QeY Qad Qae.
Open Scope N_scope.
  Lemma YJm {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a.
Proof.
intros(_&_&_&Block&Tx&Msg&_&_&_&_&_&_&_&Group&_)a[B|[T|[M|(r&b&len&I&Seg&W)]]];unfold YC in*;try lia.
destruct(proj1 Group r I)as(Ready&Apart).
pose proof(YkW bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(YerA s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
lia.
Qed.
Theorem YfZA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:YeZ s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YeZ t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ix H P Al Span BG TG D B Keep.
destruct(YB4 s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L).
pose proof(proj1 L)as Layout.
pose proof(proj1 Layout)as Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(proj2(YdeZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L P Al Span BG TG D B _)).
intros a Cell;apply Keep.
- exact(YJm s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- exact(Yt4 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
End Qlb.
Module Qo5.
Import QaC Qaa.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qbu Qbb QaK QadD Qjm QcN Qfk Qb0 Qbi Qa8 QAs QvW.
Lemma YfZB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yfs s floor child a b ->Ybh s child msg ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall off,off=168 \/off=176 ->Yl t child off=Yl s child off) ->Yfs t hp child a b/\Ybh t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YFH s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yn in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdBa s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&BT&TF&Fence&Top&First&_).
assert(h=hp)by(change(Yn s h)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YkW bs pl rows n bo arr tx log builder fence first)as Prefix.
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(P:forall r,YaR s hp r ->Yav owns r ->YaR t hp r).
{ intros r Row Sep;apply(YeU s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof(proj1 Row)as Ready.
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(YerA s hp r bs base len Ready Seg(Sep _ _ base len Prefix Seg)).
apply Keep;lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)child i)by(intros i I;unfold Y8;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;rewrite Off by lia;lia. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold Yfs;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybh in*;rewrite !C,!M by auto;exact L.
Qed.
End Qo5.
Module QbFU.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac Qaj.
Import Qan QaD Qab Qay.
Import alignment.
Import QeF.
Import alignment.
Import Qa9 Qao Qb0 Qay Qxx Qgo.
Local Opaque guestAst Yi evaluate.
Import QbFQ Qbu Qaje Qyl QeY Qb9o QbFP QbFT QdH.
Theorem YfZC input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account_optional in reached QG.entry_call start main sys ->reached main sys opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeZ en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yem en bs tx target ->YH child ->Ydh en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->YeZ t bs pl rows n bo arr tx log builder msg fence first/\ Ydh t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Mode Fr(_& (floor&Rows) &Links)Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof Ix as(R&Cache&Ac&Bl).
assert(Phase:Qb9o.account_key_phase true en tx target).
{ destruct Mode as[(Hi&Fit)|(Ar&Br)];[left;auto|now right]. }
unfold opt in Run;rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yec 8 "addr")_ _ _ _ eq_refl Run)as(after&Mark&Tail).
assert(A:reached opt en(YnI opt)after).
{ unfold opt at 1;rewrite(proj1 installed_account_marks);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Mark)]. }
pose proof(Y42 en after bs pl rows n bo arr tx log builder msg fence first(YD bs) (Build_record_table 8 20 24 32) "addr" target R Cache(or_introl eq_refl)eq_refl Me Key Mark)as Ca.
pose proof(YfZ6 input ctxt s0 k sys en en after t rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode eq_refl Key Mark Ca A Tail)as It.
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory en)msg off).
{ intros off Fit;unfold Y8;apply f_equal;apply(YfZ5 input ctxt s0 k sys en en after t target rv(msg+n2w off)%w lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark);try assumption;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
unfold Qaje.ordered_message_handles in*.
split;[split;[exact It|unfold Qaje.ordered_message_handles;rewrite !W by lia;exact Handles]|].
split;[exact(proj1 It)|split].
- apply(YfZ9 input ctxt s0 k sys en en after t target rv child floor rowA rowB sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp Cap Fr Links Rows);try assumption.
+rewrite(proj1 Rows),(proj1 Links);exact(proj1 Handles).
+rewrite(proj1(proj2 Rows)),(proj2 Links);exact(proj2 Handles).
- assert(Keep:forall off,off<=176 ->Y8(memory t)child off=Y8(memory en)child off).
{ intros off Bound;unfold Y8;apply f_equal.
apply(Yf49 input ctxt s0 k sys en en after t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Site A R Phase Me Key Mark Sp);try assumption;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ybh;rewrite !Keep by lia;rewrite !W by lia;exact Links.
Qed.
Import Qb2N QaD QT QU Qaw Qan Qah QQ Qac QbB Qab Qaj QJ Qfn QhJ QY QN QtL QG Qbs.
Open Scope N_scope.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qbw QEa QRr Qlb Qo5.
Theorem YfZD input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let opt:=Yh guestFn_get_account in reached QG.entry_call start main sys ->reached main sys opt en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeZ en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yem en bs tx target ->YH child ->Ydh en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->YeZ t bs pl rows n bo arr tx log builder msg fence first/\ Ydh t bs pl rows n bo arr tx log builder msg fence first child rowA rowB.
Proof.
intros D start main opt Sys Site U P Time Floor Order Ix Key Mode Fr Links Sp Cap Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(Yd7y input ctxt s0 k en t rv D Root Run)as(args&ls0&result&z&A0&L0&Get0&HighK).
unfold opt in Site,Run;rewrite YwS in Site,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 Me),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Key;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Key;rewrite Key in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(YfZC input ctxt s0 k sys e z target result child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB D Sys Read U P Time Floor Order(lookup_handles_data en e _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)K(YB3 en e bs tx target Mode eq_refl eq_refl eq_refl)Fr(YnM en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Links)Sp Cap Get0)as(Iz&G& (floor&Rows) &L).
pose proof G as(hp&_&_&_&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
set(b:=set_var(strlit "a")result(set_locals(locals en)z))in*.
destruct(YaE empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yj t=Yj u)by exact(eq_trans Frame(Ykd _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame z u hp top).
{ destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;constructor;try assumption;try reflexivity;try(split;[lia|exact Lim]);intros;reflexivity. }
assert(At:reached main sys YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(returning_empty_account_heap_frame start b u hp Map(Qaw.Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Sys At)Ptr Al Lim ltac:(lia)Empty)as(next&H&_).
exists next;destruct H;constructor;assumption. }
destruct Heap as(top&Hframe);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
pose proof(YfZA z u bs pl rows n bo arr tx log builder msg fence first hp top Iz Ptr Ht Align Span BG TG Dom Byte(fun a _=>Older a))as Iu.
pose proof(lookup_handles_data u t _ _ _ _ _ _ _ _ _ _ _ _ Iu(f_equal(@Yx HostMemory)Eq) (f_equal(@memaddrs 64 HostMemory)Eq)(f_equal(@be 64 HostMemory)Eq))as It.
split;[exact It|split;[exact(proj1(proj1 It))|]].
assert(Slots:forall off,off=168 \/off=176 ->Yl t child off=Yl z child off).
{ intros off Dis;unfold Yl;apply HighK;destruct Fr as(F&B&_);change scratchEnd with 2965299200 in B;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfZB z t bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB hp G Ptr Rows L(eq_trans(f_equal(@memaddrs 64 HostMemory)Eq)Dom)(eq_trans(f_equal(@be 64 HostMemory)Eq)Byte) (fun a _ Bound=>eq_trans(f_equal(fun x=>memory x a)Eq)(Older a Bound))Slots)as(Rt&Lt).
split;[exists hp;exact Rt|exact Lt].
Qed.
End QbFU.
Module QbFV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QN Qa2 Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qak QbD Qaq Qac QeU Qmn Qnb Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qyl Qakg QqO.
Import Parameters SourceSemantics.
Lemma indexed_stack_writer {F} root(start:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped start ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcR root start(fun x=>Yew x ev rec bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbK k 7 f((proj1(forallb_forall _ _))Ks f(YCs f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9D x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdeP x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdeQ(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdeR(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Import Qb4c.
Definition blob_effect:=Qb4c.blob_effect.
Definition YerD:=Qb4c.YerD.
Local Opaque guestAst.
End QbFV.
Module QVg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qb9 QbA Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmZ Qbs QQ ProtectedGlobal.
Import Qam QZ.
Local Opaque Yi guestAst evaluate dispatcher.
Import lemmas.
Import QcR Qbm.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Definition YsC:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Const(n2w 5)].
Definition YfZE(e:exp 64):exp 64:=panLang.Load One(Op asm.Add[e;panLang.Const(n2w 32)]).
Definition YGx:=YfZE(Ybb(strlit "ev")112).
Definition balance_tail:prog 64:=match Yh guestFn_op_selfbalance with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example balance_shape:Yh guestFn_op_selfbalance=Seq YsC(DecCall(strlit "a")One(strlit "get_account")[YGx]balance_tail).
Proof. reflexivity. Qed.
Lemma YfZF {F}(s t:state 64 F)ev r addr:mapped s ->YF s ev ->(forall i,List.In i Y8i ->addr<>(ev+n2w i)%w) ->evaluate(YsC,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Sep Run;destruct mark_slot_programs as(Calls&Globals).
pose proof(YCX YsC s ev(YdB Yd3Y)Y8i addr(proj1 M)Ev(Yz5 _ _ Globals) (Yxj _ _ Calls)eq_refl Sep)as Safe.
exact(YhE YsC s addr(proj1 M)Safe(YsC,s)(reached_root _ _)eq_refl r t Run).
Qed.
Lemma YfZG {F}(s:state 64 F)ev msg target vs:mapped s ->YH ev ->YF s ev ->Yl s ev 112=Word msg ->Yl s msg 32=Word target ->extra.OPT_MMAP(eval s)[YGx]=Some vs ->vs=[ValWord target].
Proof.
intros M Fr Ev Ptr Field;pose proof(YMX s _ _ _(YdJ s _ ev 112 Ev)(Ycn s ev 112 M Fr ltac:(lia)eq_refl)Ptr)as Msg.
change(eval s(Ybb(strlit "ev")112)=Some(ValWord msg))in Msg.
unfold YGx,YfZE;cbn[extra.OPT_MMAP eval];rewrite Msg;cbn[extra.OPT_MMAP];change(match mem_load One(msg+(n2w 32+n2w 0))%w(memaddrs s) (memory s) (structs s)with Some v=>Some[v]|None=>None end=Some vs ->vs=[ValWord target]).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(memory s(msg+n2w 32)%w=Word target)in Field;rewrite Field;intros[= <-];reflexivity|discriminate].
Qed.
End QVg.
Module QbFW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qff QfX QaU QeU Qbn.
Local Opaque Yi guestAst evaluate dispatcher.
Import QG Qod.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qa6 QVg.
  Theorem YfZH {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev ->w2n msg+40<=scratchStart ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeh(effect_function YcP fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaZ o ->P y) -> (forall en z v,reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZF s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZF s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGx]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGx])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZG mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGx](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbFW.
Module QKi.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qak.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qwf Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq QG.
Import SourceSemantics.
Import QT QN QU QdF Qao Qab QdL.
Import asm.
Import Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qub Qo3.
Import Ql8 Qwi Qgz Qab QT QN QU Qao Qa3 Qoa Qa6 QaM Qak QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ.
Open Scope N_scope.
Import QbF2 QbM.
Import FrameIterationWork Qbd.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qak QU QJ QT QN Qab QC7 Q4B QCl QdF Qbd FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT QRI Qwf.
Import Qbq.
Import QdF QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Qwi QU Qoa Qa6 QaM Qak QG.
Import ProtectedGlobal Qau Qa8.
Import Qbz Qao QwY Qje QbBu QiS Qjz QN QT QJ QbF2 QbM Qbd Qa3.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import Qak QPj QjT Qbq QG Qa4.
Import QaP Qkt.
Import QCl.
Import QBF.
Import QbM QwY Qje QbBu QiS Qjz.
Import QDC.
Import QRI Qwf.
Import FrameIterationWork.
Import QmG QQa.
Import QdF QdL Qmk.
Import QaR QfR Qqm QJ.
Import QU Qao Qa6 QN QT QnJ Q2f QPr QD7 Qa3.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz Qab.
Import Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO.
Import QbF2.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qex QaH Qbs.
Import QPj QjT Qbq.
Import QaP.
Import QCl.
Import QbM QwY Qje QbBu QiS Qjz.
Import QDC.
Import QRI Qwf.
Import QmG QQa.
Import QdF QdL Qmk.
Import QaR QfR Qqm.
Import Qa6 QnJ Q2f QPr QD7.
Import Qbz.
Import QU2.
Import Qhz QAt QlD Qi7 Qub Qo3 Ql8 Qwi Qgz.
Import Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO QbF2.
Import QN QT QJ QU QPa QG QPO Qoz Qtb QbL Qak QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import QC7.
Import Qa9F Q4B Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YAR {F} root(start s z:state 64 F)op fname hbody ret: (exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yi(fname)=Some([], (hbody,One)) ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->exists en t value,reached root start(hbody)en/\ Yj en=Yj s/\evaluate(hbody,en)=(Some(panSem.Return value),t) /\Yj z=Yj t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yrk _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Tick:clock s<>0).
{ pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(fname)[](hbody)ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.
Lemma YAQ {F} root(start s z:state 64 F)op fname hbody exn: (exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(fname)))) ->FLOOKUP Yi(fname)=Some([], (hbody,One)) ->code s=Yi ->Ya s(strlit "op")(n2w op) ->reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->exists en t,reached root start(hbody)en/\ Yj en=Yj s/\evaluate(hbody,en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t.
Proof.
intros Route Fn C O At Run.
destruct Route as(n&R).
pose proof(YGY _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YlD _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(fname) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Entry:QJ.entry_call s(fname)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=hbody).
{ assert(Look:lookup_code(code s)(fname)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yak _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(hbody,en))as[[res|]u]eqn:Body in Run; [destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
  Definition YCf:list N:=[71;49;59;63;60;84;93].
Definition YuQ(op:N):decl 64:=match op with|71=>guestFn_op_selfbalance|49=>guestFn_op_balance|59=>guestFn_op_extcodesize|63=>guestFn_op_extcodehash|60=>guestFn_op_extcodecopy|84=>guestFn_op_sload|_=>guestFn_op_tstore end.
Definition YfZI(op:N):mlstring:=match op with|71=>strlit "op_selfbalance"|49=>strlit "op_balance"|59=>strlit "op_extcodesize"|63=>strlit "op_extcodehash" |60=>strlit "op_extcodecopy"|84=>strlit "op_sload"|_=>strlit "op_tstore" end.
Lemma YG6 op:List.In op YCf ->exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(YfZI op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];eexists;reflexivity. Qed.
Lemma YG5 op:List.In op YCf ->FLOOKUP Yi(YfZI op)=Some([], (Yh(YuQ op),One)).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
    End QKi.
Module QbFX.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qb9 Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaa Qbn.
Import Qkj QaI QDC Qkt QPj QjT QaR Qa4 QRI Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq.
Import SourceSemantics.
Import QT QN Qao Qab QdL QaI.
Import asm.
Import Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QaI QaN Qao Qa6 Qaa QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qb9 QlD QeL Qi7 SiteTracker Qbn Qub Qo3.
Import Ql8 Qwi Qgz Qab QT QN Qao Qa3 Qoa QaN QaI Qa6 QaM Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qbz Qao QwY Qje QiS Qjz QN QT QJ.
Open Scope N_scope.
Import QbF2 QsY QbM.
Import FrameIterationWork Qbd.
Local Opaque Yi guestAst evaluate dispatcher.
Import QJ QT QN Qab Q4B Qbd FrameIterationWork.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaP Qex QaH Qbs.
Import QDC Qkt QPj QjT QRI.
Import Qbq.
Import QdL Qmk.
Import QaR QfR Qqm.
Import Qbb QnJ Q2f QPr QD7.
Import QU2 Qkj.
Import Qhz QAt QlD QeL Qi7 Qbn Qub Qo3 Qwi Qoa QaN QaI Qa6 QaM Qaa.
Import ProtectedGlobal Qau Qa8.
Import Qbz Qao QwY Qje QiS Qjz QN QT QJ QbF2 QsY QbM Qbd Qb9 Qa3.
Import FrameIterationWork.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qbd Qex QaH Qbs.
Import QPj QjT Qbq Qa4.
Import QaP Qkt.
Import QBF.
Import QbM QwY Qje QiS Qjz.
Import QDC.
Import QRI.
Import FrameIterationWork.
Import QmG QQa.
Import QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qao Qa6 QN QT QnJ Q2f QPr QD7 Qa3.
Import Qbz.
Import QU2.
Import ProtectedGlobal.
Import Qhz QAt QlD Qi7 Qbn Qub Qo3 Qaa Ql8 Qwi Qgz Qab QaI.
Import QaN Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM Qb9 QeL QZO.
Import QbF2 QsY.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa Qau Qa8.
Import Qex QaH Qbs.
Import QPj QjT Qbq.
Import QaP.
Import QbM QwY Qje QiS Qjz.
Import QDC.
Import QRI.
Import QmG QQa.
Import QdL Qmk.
Import QaR QfR Qqm.
Import Qa6 QnJ Q2f QPr QD7.
Import Qbz.
Import QU2.
Import Qhz QAt QlD Qi7 Qub Qo3 Qaa Ql8 Qwi Qgz.
Import QaN Qbb SiteTracker.
Import Qkj.
Import MessageFields.
Import QaM QeL QZO QbF2 QsY.
Import QN QT QJ QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qbn Qa9F Q4B Qa3 Qb9 Qao QaI QE6.
Import ProtectedGlobal Qa3D.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfZJ:list N:=[85;255].
Definition Yvr(op:N):decl 64:=match op with 85=>guestFn_op_sstore|_=>guestFn_op_selfdestruct end.
Definition YfZK(op:N):mlstring:=match op with 85=>strlit "op_sstore" |_=>strlit "op_selfdestruct" end.
Lemma YWg op:List.In op YfZJ ->exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(YfZK op))).
Proof. intros[<-|[<-|[]]];eexists;reflexivity. Qed.
Lemma YWf op:List.In op YfZJ ->FLOOKUP Yi(YfZK op)=Some([], (Yh(Yvr op),One)).
Proof. intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Lemma YfZL {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:Ywn[96;104]a e=true ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N(Lx&Cx&Ox)Run Flow.
pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaL _ _ _ N)as((Fe&_) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B0&_).
refine(YfWq x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybm _ _ _ _ Run))D B0 _ Lx Cx Ox).
intros addr Aw;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
  End QbFX.
Module QbFY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qff QfX Qak QbD Qaq QaU Qac Qaf Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu QLm Qcn QsB Qwi Qub Qgz.
Import SourceSemantics.
Import QbC8 Qeq Qah Qag.
  Import QbEB Q9c QbD2.
  Definition YfZM(f:mlstring):=division_boundary f||bool_decide(f=strlit "u256_addmod") ||bool_decide(f=strlit "calculate_blob_gas_price").
Definition YfZN op:=Yxy YfZM 5 op.
Import Q9c Qfs Qkj QbCw QdZ QfN QbW Qeq QgH QC7 QaF.
  Lemma YfZO input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a ->YfZM f=true ->YN site f args ->YcR Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfZM,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(YDC Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
Qed.
  Theorem YfZP input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZN op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfZN,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport YfZM(fun site f args B H=>YfZO input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Lemma YfZQ input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->YfZM f=true ->YN site f args ->YcR Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold YfZM,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Stack|Div]|Mul]|Add]|Blob].
- exact(Y6h Yz s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k divide_words _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YG2 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k multiply_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YG2 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_u256_addmod)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k add_mod _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YG2 x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(Yh guestFn_calculate_blob_gas_price)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfSK input ctxt s0 k blob_price _ z o D(reached_trans _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yib YLZ Yz=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y8X x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG2 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG2 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YG2 x z ev Fr K 88 ltac:(lia));exact L88.
Qed.
Theorem YfZR input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZN op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfZN,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGY _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlD _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(YpZ _ _ P Transport YfZM(fun site f args B H=>YfZQ input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaC YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeA u t ev rec(f_equal(@Yx _)End)(Y90 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qzq QlC QaQ QeC QdU Qe0 Qbz QL8.
  Theorem YfZS input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZN op=true ->Y2j op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
destruct(Y73 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
apply(YfKv a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YU8 input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfZP input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
Import Qeq QQ QG QN QT Qah QJ Qae Qad.
Import Parameters.
Import QQI QLm QfX Qff QsB Qcn QgH QZ Qao Qaa QbD Qac QY Qab Qaj Qap Qak QU Qag ProtectedGlobal QaG QaF FrameIterationWork Qaf QaU Qbd Qau Qaq.
  Theorem YfZT input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YfZN op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1d s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye1b s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(Yd8r Yz s P(fun x y D0 _ _=>Ye1c s x y ev rec(w2n ws+640)D0)YfZM _ Ms 5 op(YaY s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
unfold YfZM,division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Basic|Div]|Mul]|Add]|Blob].
- destruct(YEH Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSK input ctxt s0 k divide_words en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yib YLZ Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSK input ctxt s0 k multiply_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yib YLZ Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Add;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_u256_addmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSK input ctxt s0 k add_mod en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yib YLZ Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Blob;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yh guestFn_calculate_blob_gas_price,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached Yz s(Yh guestFn_calculate_blob_gas_price)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfSK input ctxt s0 k blob_price en u o D(reached_trans _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yib YLZ Yz=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yl u ev off=Yl x ev off).
{ intros off H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.
Import QUO QAt QfB QUg Qma Qat QgC.
  Theorem YfZU input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZN op=true ->Y2j op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y73 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
destruct(YfZR input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfZT input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof(proj2(YU8 input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC4 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfh a ev rec Act)|exact(Yfh a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUt a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfh a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YmS ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Ye9 ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfZP input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Import Q3o Qkf Q8d Qbi.
  Lemma YfZV {F}(s t:state 64 F)bs tx msg fence first owns P lo:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(Yrm s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yd3 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(Yewi s t bs tx msg fence first hp hp _ RU H); [unfold Yn in*;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YC in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcI s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
  Theorem YfZW input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfZN op=true ->Y2j op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y73 input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
destruct(YfZT input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfZS input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h&_&_&_&H&_&Hi&_).
change(w2n Yy)with scratchStart in Hi.
apply(YfZV a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Wint x X ltac:(lia)).
Qed.
End QbFY.
Module QbFZ.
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
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qkj QDC Qkt QPj QjT QaR Qa4 QRI Qa6 Qwi.
Import Qbb.
Import FrameIterationWork.
Import QAt Qbz Qgz Qa3 Qub Qbq.
Import SourceSemantics.
Import Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import QlD QeL Qi7 SiteTracker Qub Qo3.
Import Ql8 Qwi Qgz Qab QT QN Qao Qa3 Qoa Qa6 QaM QJ.
Import SourceSemantics Parameters.
Import Qa8 QwY Qje QiS Qjz.
Import Q0J Qgk Ql8 QV5.
Import QaP Qa6.
Import QbM.
Import QD7 Q2f.
Import QmG QQa.
Import SiteTracker.
Import MessageFields.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBF Qcu QsL QU5 Qa4.
Import Qkt.
Import Qa9F Qa3 QE6 Qa3D.
Import Qmk Qj4 Qbb QadP Qdu Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz QL8 QN QT QJ.
Import Qao Qab ProtectedGlobal FrameIterationWork Qbd Qau.
Import QAt QbFY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfZX:list N:=[8;74].
Lemma YfZY(b:N):List.In b YfZX ->YfZN(n2w b)=true/\Y2j(n2w b)=true.
Proof. intros[<-|[<-|[]]];vm_compute;split;reflexivity. Qed.
End QbFZ.
Module QbFa.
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
Import Qzk Qam QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab QaH.
Import SourceSemantics.
Import QbBu QfB QwD Q29 Qjz Qao QaS.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import extra.
Import option.
Import QhC QU Qcs Qam.
Local Transparent evaluate.
  Lemma YfZZ {F}(z x:state 64 F)rec w:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yrg,z)=(None,x) ->globals x=globals z/\forall a,a<>(rec+n2w 24)%w ->memory x a=memory z a.
Proof.
intros Cur Snap E;unfold Yrg in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval ?u(YfH _ _)]=>rewrite(YdJ u _ _ 24 Cur)in E end.
cbn[eval]in E;unfold Ya in Snap;rewrite Snap in E;cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
injection E as<-.
split;[reflexivity|intros addr Sep];apply(YDz addr(rec+n2w 24)%w[Word w] (memaddrs z) (memory z)m);[split;[exact Sep|exact I]|exact Store].
Qed.
Local Opaque evaluate.
  Theorem YfZa {F}(z x:state 64 F)ev rec w:mapped z ->mapped x ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Ya z(strlit "snapshot")w ->evaluate(Yrg,z)=(None,x) ->YH ev ->w2n rec+104<=w2n ev ->YcF z ev rec -> (forall a,Yev z ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) ->YcF x ev rec/\(forall a,Yev x ev a ->Yev z ev a) /\ forall j,(j=8 \/j=88 \/j=232) ->memory x(ev+n2w j)%w=memory z(ev+n2w j)%w.
Proof.
intros Mz Mx Cur Snap Run Fr Gap Pk Where.
destruct(YfZZ z x rec w Cur Snap Run)as(G&Keep).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R24:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,Yev z ev a ->memory x a=memory z a).
{ intros a A;apply Keep;intro E;subst a;destruct(Where _ A)as[E|[E|(Lo&_)]]; [apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by lia;lia|rewrite R24 in Lo;lia]. }
split;[|split].
- apply(Yop z x ev rec Pk(YBf z x Mz Mx));[intros low L;unfold YaK in*;rewrite G;exact L|exact Kp].
- intros a A;exact(Y8z z x ev rec a Pk Kp A).
- intros j J;apply Keep;intro E;apply(f_equal(@w2n 64))in E;rewrite R24,Off in E by(destruct J as[->|[->| ->]];lia);destruct J as[->|[->| ->]];lia.
Qed.
End QbFa.
Module QbFb.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ QiF Qc2 Qao Qa3 Qoa Qa6 QJ QaM Qaj Qbm.
Import alignment.
Import Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa8.
Import Qab Qaj QLu QaM QIL Qp6 Qg7 QaT Qau Qbk QaD QCb Qady QSK Qaje Q1I Q0p.
Theorem YfZb {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygh s child rec root bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->Ya s(strlit "addr")addr ->YdEu s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Fr Root M Live Handles Addr Supported Run.
pose proof Live as(_&_&_&_&aa&bb&R&_).
pose proof(YdEv s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycn s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybt s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygh en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Yo0 s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybt).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
apply(Ydda fin t bs msg(f_equal(@Yx _)FrT)).
exact(Yddg en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Handles Field M eq_refl eq_refl eq_refl SetCall).
Qed.
End QbFb.
Module QbFc.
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
Import asm.
Import SourceSemantics Parameters.
Import Qaa QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QQ Qak Qaj QaX Qad QaT Qhf QbY Qab Qau Qfw Qa8 Qbk Qao Qa3 Qoa Qa6 QLu Qp6 QIL Qady QCI Q0h QF6 Qgo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL Qady.
Import QF6 Qbk Qa6 QCI Q0h QIc Qao Q0p QzK Qaju QbFb.
Lemma YfZc {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->Yk2 s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s name(ev+n2w 240)%w ->evaluate(YdFO name,s)=(None,t) ->Yk2 t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Root(Live&Ix&Handles)Word E.
pose proof(YdFP s t name ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Live Word E)as Pt.
destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9l s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:Ygh en ev rec root bs pl rows n bo arr tx log builder msg fence first)by exact(Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(YdEw en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)as W.
assert(K:Yem en bs tx(ev+n2w 240)%w).
{ left;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart;lia. }
pose proof(Ydd0 en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen(Yi1 s en bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)K Addr W Run)as(Iz&_).
pose proof(YfZb en z ev rec root bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w rv Fr Root M Pen Handles Addr W Run)as Hz.
split;[exact Pt|split;[exact(Yi1 z t bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))|exact(Ydda z t bs msg(f_equal(@Yx _)Frame)Hz)]].
Qed.
End QbFc.
Module QbFd.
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
Import asm.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qc7.
Import ProtectedGlobal Qav.
Import QaX QaT Qhf Qbo QbY Qab Qau Qfw Qa8 Qao Qa3 Qoa Qa6 QLu Qjy QIL Qbc QCI Q0h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM QIL Qbc.
Import Qa6 QCI Q0h QIc Q4l Qlo Qbo.
Definition price_site(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")|_=>false end.
Definition price_callees:=Eval vm_compute in grow_preparation 18(source_callees(Yot 244)++source_callees(Yot 250)).
Definition YfZd f:=existsb(fun g=>bool_decide(f=g))price_callees.
Example price_spine_checked:forallb(YaF price_site YfZd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition price_prefix op:=before_mark price_site(Yot op).
Definition YfZe op(p:prog 64):=arithmetic_read_only(arithmetic_reader 5)p||match p with|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=YdFO(Yhu op)) |_=>false end.
Definition YfZf f:=arithmetic_reader 12 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2").
Example price_prefix_checked op:op=244 \/op=250 ->checked_binding_spine price_site YfZd(Yot op)=true/\ fallthrough_check(YfZe op)YfZf(price_prefix op)=true/\ keeps_operand_on_descent(Yhu op)(YfZe op)(price_prefix op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QbFd.
Module QbFe.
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
Import asm.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf QaM Qc7.
Import QU ProtectedGlobal.
Import QQ Qaj QaX Qac QaT Qhf QbY Qab Qau Qfw Qa8 Qao Qa3 Qoa Qa6 QLu QIL Qbc QCI Q0h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL.
Import Qa6 QCI Q0h QIc Qao QzK QbFc QbFd Qbc.
Theorem YfZg {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Yk2 x ev rec root bs pl rows n bo arr tx log builder msg fence first in J s ->Ya s(Yhu op)(ev+n2w 240)%w ->evaluate(price_prefix op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->J x ->J y).
{ intros x y E;apply(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(price_prefix_checked op Op)as(_&Checked&Keeps).
refine(YdF0(price_prefix op)s J(Yhu op)(ev+n2w 240)%w Same(YfZe op)YfZf _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(YdD _(Yb3 5)q Read x y None(YJ _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+assert(Orig:q=YdFO(Yhu op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(YfZc x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold YfZf in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(Yb3 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Ynw x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+apply bool_decide_spec in Charge;eapply YddT;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;eapply YddT;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
End QbFe.
Module QbFf.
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
Import asm.
Import SourceSemantics Parameters.
Import QN QT QJ QaM Qc7.
Import QU ProtectedGlobal.
Import QQ QaX Qac QaT Qhf Qcx QbY Qab Qau Qfw Qa8 Qao Qa3 Qoa Qa6 Qbj QLu Qjy QIL QCI Q0h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbj ProtectedGlobal Qau Qa8.
Import Qab QLu Qjy QaM QIL.
Import Qa6 QCI Q0h Qao QzK QbFd QbFe Qcx Q4l QTX.
Theorem YfZh {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yk2 s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(Yhu op)(ev+n2w 240)%w ->reached(Yot op)s goal x ->price_site goal=true ->Yk2 x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site YfZd price_spine_checked _(proj1(price_prefix_checked op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfM _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(YfZg op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Ynw t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QTX.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
End QbFf.
Module QbFg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaH QJ Qj2 Qa4 FrameIterationWork Qb6 Qap Qaz QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import QuJ Qcn Qbq QSx QnR QeY.
Theorem YfZi {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log builder msg fence first:let L:=fun u=>Yder u bs pl rows n bo arr tx log builder msg fence first in let G:=fun u=>YeZ u bs pl rows n bo arr tx log builder msg fence first in mapped s ->L s -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->~YdCp a ->L a ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> (~Yden a op) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall x,driver_prefix s x ->reached driver s Yb8 x/\ G x/\(Yan Yar x=true ->L(dec_clock x)).
Proof.
intros L G M Start Finish Other Run Time x Past.
assert(Lf:forall u v:state 64 F,Yj v=Yj u ->L u ->L v).
{ intros u v E(R&ev&rec&Fr&Low&Gap&Stack);split.
- exact(YMF u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj v)ev rec);now rewrite E]]]. }
induction Past as[|u v Past IH On Iter].
- split;[apply Yaxn|];split.
+exact(YMF s(Yc9 s)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Start)).
+intros _;exact(Lf s(dec_clock(Yc9 s))eq_refl Start).
- destruct IH as(At&R&Live);destruct(Yfe u On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YCu _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(YaC YE YR(dec_clock u))as(j&W).
destruct(Ydet s lower bs pl rows n bo arr tx log builder msg fence first M Finish Other _ _ j Inside Iter W ltac:(lia) (Live On))as(Gv&Lv).
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact Gv|intro Next;exact(Lf v(dec_clock v)eq_refl(Lv Next))].
Qed.
End QbFg.
Module QbFh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qak.
Local Opaque Yi guestAst evaluate dispatcher.
Import QaM QgS QQ QRj QLT QoC QdS QbE.
Lemma YfZj {F}(s t:state 64 F)key f args ev cost:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->YyB s t key f args ->Yae s ev ->Yae t ev.
Proof.
intros Price M Fr Ev(vs&p&ls&sh&val&z&Args&Look&Run& ->)B.
set(en:=set_locals ls(dec_clock s))in*.
change(Yae z ev).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YsM in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Ydc0 en z ev _ M Fr Ev Run Logic.I B).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxl en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Mem;left;rewrite Yo by lia;lia).
apply(Yjs s z ev);[now rewrite Gl|intros j J;apply Header;unfold YnG in J;intuition lia|exact B].
Qed.
End QbFh.
Module QbFi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import QnC QdD QaM QQ QRj QLT QoC QSG Qax QeA QCI QbFh QbE.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfZk {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->Yae s ev ->YgF s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Yae u ev/\YgF u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\YpH s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YY0 Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YY0 Scan s t.
- destruct p;try solve[YY0 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|YY0 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YyB s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YZY s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
pose proof(YdEG operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfZj s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind Buf)as Bmid.
destruct(IH rest mid last q consumed _ Next Mid Fr Bmid New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
End QbFi.
Module QbFj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import QnC QdD Qfo Qjy QaM QQ QRj QLT QoC QSG Qax QeA QCI QbFh QbE QeY.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem YfZl {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev -> (Yae s ev/\YeZ s bs pl rows count bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ (Yae u ev/\YeZ u bs pl rows count bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\YpH s u ev/\globals u=globals s/\(scanned_to operand_name fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac YY0 Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- YY0 Scan s t.
- destruct p;try solve[YY0 Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(YsM f)as[cost|]eqn:Price;[|YY0 Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:YyB s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(YZY s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
pose proof(YdEG operand_name s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
pose proof(YfZj s mid _ f _ ev cost Price M Fr(proj1(proj1 Live))Bind(proj1 Buf))as Bmid.
pose proof(Y16 s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr(proj1(proj1 Live))Bind(proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr(conj Bmid Hmid)New At NextTo Body)as(u&fin&Reach&Eval&Data&Bu&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End BufferedTracking.
Theorem YfZm {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YH ev ->(Yae s ev/\YeZ s bs pl rows n bo arr tx log builder msg fence first) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yh(Yax op))s(Ypt op)u/\ evaluate(Ypt op,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ (Yae u ev/\YeZ u bs pl rows n bo arr tx log builder msg fence first) /\YgF u ev rec bs pl rows n bo arr tx log builder msg fence first a b/\YpH s u ev/\globals u=globals s/\Ya u(Yhu op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold Ypt,YcMp.
destruct(scan_message_operands 8(Yh(Yax op)))as[q price]eqn:Cut;cbn.
destruct(YfZl(Yhu op)8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live(reached_root _ s)ltac:(discriminate)Run)as(u&last&R&E&Frame&Bu&G&Hi&Gl&Key).
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End QbFj.
Module QbFk.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Ql3 Qbm.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qcn QGd QdH Qb0 ProtectedGlobal Qau Qa8.
Import QnC Qab QLu Qjy Qfo QCI QbFi QbE QeY QbFj.
Theorem YfZn {F} op(s t:state 64 F)ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b: (op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->YZ s ->child_arena s rec ->YjY ev rec tail ->YH root -> (root=ev \/w2n ev+280<=w2n root) ->Ya7 s ev rec ->(Yae s ev/\YeZ s bs pl rows n bo arr tx log builder msg fence first) ->Ybh s ev msg ->Ydh s bs pl rows n bo arr tx log builder msg fence first root a b ->evaluate(Yh(Yax op),s)=(Some(panSem.Return ret),t) ->exists u last,reached(Yh(Yax op))s(Ypt op)u/\ evaluate(Ypt op,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Ya u(Yhu op)(ev+n2w 240)%w/\(Yae u ev/\YeZ u bs pl rows n bo arr tx log builder msg fence first) /\YZ u/\child_arena u rec/\Ya7 u ev rec/\Ybh u ev msg/\ Ydh u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(YdDN s bs pl rows n bo arr tx log builder msg fence first root ev a b G(proj1 Geo)Links)as Child.
destruct(YfZm op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M(proj1 Geo)Buf(conj Stack Child)Run)as(u&last&R&Body&Eq&Bu& (St&New) &High&Gl&Key).
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h&f&top&Ptr&Ord);exists h,f,top;split;[unfold YaI in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(YdDn s u ev root High Fr Above)as(KeepA&KeepB).
assert(Share:Ybh u root msg).
{ destruct G as(_& (floor&A&B&_) &_);destruct New as(_& (hp&Pa&Pb&_) & (At&Bt));unfold Ybh;split;congruence. }
exact(YdDN u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End QbFk.
Module QbFl.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qao Qa3 Qoa Qa6 QaZ QJ QaM Qaj Qba.
Import alignment.
Import Qbu Qaa QbK QJ.
Import SourceSemantics Parameters.
Import Qae.
Import Qcn Qbj QG9 QdH ProtectedGlobal Qau Qa8.
Import QaG Qm4 Qhh MessageFields.
Import QjZ QeY.
Lemma YfZo {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start Ynz s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->YeZ s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first child a b ->YiW s(strlit "csnap"::YfT) ->evaluate(Ynz,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\ Ya7 en child rec/\(YeZ en bs pl rows n bo arr tx log builder msg fence first/\Ydh en bs pl rows n bo arr tx log builder msg fence first child a b) /\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev&Cur&Empty&Stack)Ix G Keys Run.
destruct(YdAA root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya7 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yl in*;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
split.
{ apply(YUn s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(YbJ _ _ _ _ R),(YbJ _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(YdDO s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yn in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbJ _ _ _ _ R),(YbJ _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold Y8;rewrite Header by lia;reflexivity.
- unfold Y8;rewrite Header by lia;reflexivity.
Qed.
End QbFl.
Module QbFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QZ QfG QaG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import Qex Qam Qcu QaU QjJ QcB Qbs QzE QSR QbD Qbc Qdu Qaq QcF QdC QaRN QaO.
Definition YfZp(f:funname):=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Local Example transfer_prefix_checked:Ye8(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YfZp f)YvA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfZq {F}(en z:state 64 F)ev msg r(P:state 64 F->Prop):mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x,P x ->Yl x msg 104=Word(n2w 0)) -> (forall site f args,YfZp f=true ->YN site f args ->YcR YvA(YD9 en msg)P site f args) ->P en ->evaluate(prologue,en)=(r,z) ->Yah r ->P z.
Proof.
intros M Active Dom Link Move Code Actions Init Run Good.
pose proof(YYN en ev msg Active Dom Link)as Read.
set(st:=YD9 en msg).
assert(Plan:Yej YvA st P YvA).
{ refine(Y1X YvA st P _ _ YvA M Move _ _ transfer_prefix_checked).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _(M:mapped st)Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YdD prologue_reads(@YbNF F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here;apply orb_true_iff in K as[ReadFn|Write];[|exact(Actions site f args Write Here)].
intros x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _(M:mapped st)Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbNF f ReadFn vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex). }
assert(Pst:P st)by(exact(Move en st M eq_refl eq_refl eq_refl Init)).
rewrite evaluate_eqn in Run;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold Ybb,YfH in Read;rewrite Read in Run.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in Run.
change(match evaluate(Seq YvA Yk8,st)with|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals en)(strlit "msg")))u)end=(r,z))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YvA,st))as[[out|]mid]eqn:Prefix.
- injection Run as<- <-;pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Good)as Pmid.
eapply(Move mid);[exact(YI _ st _ _ Prefix M)|reflexivity|reflexivity|reflexivity|exact Pmid].
- pose proof(Plan st _ mid(reached_root _ _)Pst Prefix Logic.I)as Pmid.
destruct(evaluate(Yk8,mid))as[o last]eqn:Tail;injection Run as -> <-.
assert(Named:Ya mid(strlit "msg")msg)by(exact(Ybf(strlit "msg")YvA eq_refl st mid _ Prefix Logic.I)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
eapply(Move mid);[exact(YI _ st _ _ Prefix M)|exact(Ycb3 mid last msg r Named(Code mid Pmid)Tail)|exact D|exact B|exact Pmid].
Qed.
End QbFm.
Module QbFn.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QbB4 Qgi QZ Qae.
Open Scope N_scope.
Theorem YfZr {F}(s t:state 64 F)ev l hp stop(P Q:word 64->Prop):YHm s ev l hp P ->Yn t stop ->w2n hp<=w2n stop<=scratchStart -> (forall a,Q a ->P a) -> (forall off,off=0 \/off=8 \/off=16 ->Yl t l off=Yl s l off) ->YHm t ev l stop Q.
Proof.
intros(data&n&cap&_&_& (Data&Len&Cap) &Shape&Bound&Low&High&End&Sep)Heap Room Sub Header.
exists data,n,cap;split;[exact Heap|split;[lia|split]].
- unfold Yfa;rewrite !Header by lia;auto.
- split;[exact Shape|split;[exact Bound|split;[exact Low|split;[exact High|split;[exact End|]]]]];intros a Own;specialize(Sep a(Sub a Own));lia.
Qed.
End QbFn.
Module QbFo.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qao QQ QN QT QU QZ QqX Qaa Qhy QdZ Qca QbK QAb QaP Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q2C Qgi.
Lemma YfZs {F}(s t:state 64 F)ev rec:YH ev ->Y2G s ev(w2n rec+104) -> (forall a,Ye9 ev rec a ->memory t a=memory s a) ->Y2G t ev(w2n rec+104).
Proof.
intros Fr(l&data&n&cap&Field&Vec&Pos&Fit&Before&Span&End)Out.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(K:forall base off,(base=ev/\off=88) \/(base=l/\off<=16) ->Yl t base off=Yl s base off).
{ intros base off Case;unfold Yl;apply Out;split.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Case as[(-> & ->)|(-> &Off)];cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct Case as[(-> & ->)|(-> &Off)];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l,data,n,cap;rewrite(K ev 88 ltac:(auto));split;[exact Field|].
split;[unfold Yfa;rewrite !K by(right;split;[reflexivity|lia]);exact Vec|].
exact(conj Pos(conj Fit(conj Before(conj Span End)))).
Qed.
Theorem YfZt {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y2G s ev(w2n rec+104) ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return rv),t) ->Y2G t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Err Run;apply(YfZs s t ev rec Fr Live);intros a Safe.
assert(Cells:Yd9 ev)by(apply Ylv;rewrite<-(proj2 M);apply(Ycn s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
destruct Live as(l&data&n&cap&_&_&_&_&Lo&Span&End).
exact(proj2(proj2(YczB s t ev rec err rv a _ M Empty(conj Ev(conj Cur eq_refl))ltac:(lia)Cells Safe Err Run))).
Qed.
Theorem YfZu {F}(s t:state 64 F)ev rec rv:YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y2G s ev(w2n rec+104) ->evaluate(Y6O,s)=(Some(panSem.Return rv),t) ->Y2G t ev(w2n rec+104).
Proof.
intros Fr Cur Live Run;apply(YfZs s t ev rec Fr Live);intros a Safe.
destruct(YLn s t rec rv Cur Run)as(_& [Equal|(_&Keep)]); [now rewrite Equal|exact(Keep a(proj2 Safe))].
Qed.
End QbFo.
Module QbFp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao Qaa QbK QZ QfG QaG QaH QJ QY Qa4 FrameIterationWork QaR Qbm Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa Qac FrameIterationWork Qaj.
Import Parameters.
Import QY Qex Qam Qcu QaU QjJ QcB Qkq Qbs Qae QaV Q6I Q9o QbAj QjX QAb QzE Qhy QSR QbD Qbc Qdu Qaq QcF Qf6 QbJ QTo QdC QbFm QKn QfN QdZ Qka Q2C QbFo Qa6.
Definition YfZv(child a:word 64):=Yetj child a \/a=(child+n2w 112)%w.
Lemma YfZw child rec a:YH child ->w2n rec+104<=w2n child ->YfZv child a ->Ye9 child rec a/\w2n child<=w2n a.
Proof.
intros Fr Gap[Field| ->];[exact(Yetk child rec a Fr Gap Field)|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split;[split|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i In Eq;apply(f_equal w2n)in Eq;cbn[List.In]in In;repeat destruct In as[<-|In];try contradiction;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section RegisteredStart.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbE F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yer0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfZx(s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->forall site f args x body ls rt r z,YHv f=true ->YN site f args ->reached prologue en site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->step x z.
Definition YfZy(s:state 64 F)lower:=forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->lower<=clock(snd(evaluate(prologue,en))) ->reg en ->forall site f args x body ls rt r z,YfZp f=true ->YN site f args ->reached YvA(YD9 en msg)site x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->reg x -> (reg z/\forall a,watch a ->memory z a=memory x a) /\ forall owner rec,YF en owner ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y2G z owner(w2n rec+104).
Theorem YfZz(track:Prop)(s t:state 64 F)child rec ret lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet \/YfZv child a) ->YF s child ->YH child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->((YfZx s lower/\ ~track) \/ (watch(msg+n2w 104)%w/\Yl s msg 104=Word(n2w 0) /\Yl s child 112=Word msg/\YfZy s lower)) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s -> (track ->Y2G s child(w2n rec+104)) ->reg t/\ (forall a,watch a ->memory t a=memory s a) /\ (track ->Y2G t child(w2n rec+104)).
Proof.
intros M Owned Room Before Active Fr Empty Cur Low Gap Sites Run Time Init Seed.
assert(Scratch:forall q(x y:state 64 F)r,mapped x ->YetF x y ->evaluate(q,x)=(r,y) -> (forall w,YfZv child w ->memory y w=memory x w) ->step x y).
{ intros q x y r Mx Foot Ex High R.
destruct(YetN q x y r bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun w=>w2n w+8<=w2n packet)Mx Owned Room(fun _ H=>H)Foot Ex R)as(Ry&Words).
split;[exact Ry|intros w W;destruct(Before w W)as[B|B];[exact(Words w B)|exact(High w B)]]. }
set(Live:=fun x:state 64 F=>track ->Y2G x child(w2n rec+104)).
set(G:=fun x:state 64 F=>reg x/\ (forall a,watch a ->memory x a=memory s a) /\ Live x).
assert(Initial:G s)by(split;[exact Init|split;[reflexivity|exact Seed]]).
assert(Same:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W&V);split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|intro T;exact(Yf7A x y child _(f_equal memory E)(V T))]. }
assert(Pass:forall x y,step x y ->(Live x ->Live y) ->G x ->G y).
{ intros x y Step Copy(R&W&V);destruct(Step R)as(End&Move);split;[exact End|split;[intros a A;exact(eq_trans(Move a A)(W a A))|exact(Copy V)]]. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte(R&W&V);pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhr x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros;now rewrite Mem;apply W|intro T;exact(Yf7A x y child _ Mem(V T))]]. }
destruct(YVt s t ret(proj1 M)Run)as(en&z&before&last&Entry&C&At&Path&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->Yah r ->G z).
{ intros r Ev Good;destruct Sites as[(Sites&Off)|(Watched&Zero&Link&Sites)].
2:{ assert(LinkEn:Yl en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yl z child 112)Entry)Link)).
assert(Aen:YF en child)by(change(YF(Yj en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(Ycn en child 112 Men Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YYN en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en YvA(YD9 en msg))by(eapply reached_child;[exact Both|constructor]).
refine(YfZq en z child msg r G Men Aen Den LinkEn Move _ _(Same s en Entry Initial)Ev Good).
- intros x(_&W&_);unfold Yl;rewrite(W _ Watched);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(YaP _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(YaP _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial))site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia)Rx)as((Ry&Keep) &Logs).
split;[exact Ry|split;[intros a A;exact(eq_trans(Keep a A)(proj1(proj2 Px)a A))|]].
intros _;apply(Logs child rec Aen);rewrite(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur. }
assert(Check:Yej prologue en G prologue).
{ refine(Y1X prologue en G _ _ prologue Men Move _ _ reflected_prologue).
- intros q Q x o y Here Px Ex Flow;pose proof(path_mapped _ _ _ _ Men Here)as Mx.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YdD prologue_reads(@YbNF F)q Q x y o(proj1 Mx)Ex).
- intros site f args K Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(path_mapped _ _ _ _ Men Visit)as Mx;apply orb_true_iff in K as[Read|Write].
+pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
destruct(evaluate_invariants _ _ _ _ Ex)as(D&_&B&_);refine(Move x y Mx _ D B Px).
exact(YbNF f Read vs b ls rt L(set_locals ls(dec_clock x))y o(proj1 Mx)Ex).
+apply(Pass x y);[|intros _ T;contradiction|exact Px]. apply(Sites en At Entry site f args x b ls rt o y Write Here Visit Enter Ex Flow).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ At(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)))as T.
rewrite Run,Ex in T;cbn[snd]in T;lia. }
apply(Check en r z(reached_root _ _) (Same s en Entry Initial)Ev);destruct r;[exact Good|contradiction]. }
assert(Work:G before/\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v&Ev&Done&E)|(err&handler&Ev&Err&E&Hcode&Catch)].
- split;[exact(Same z before E(Body _ Ev Logic.I))|].
split;[rewrite(f_equal(@globals _ _)E:globals before=globals z),(proj2(Ycz8 en z _ C Ev)),(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur|].
change(mapped(Yj before));rewrite E;exact(YI _ _ _ _ Ev Men).
- destruct(Yie handler before err Hcode Err Catch)as(v&ls&u&rv&_&Arg&Hand&Res).
set(h:=set_locals ls(dec_clock handler))in*.
assert(Eh:Yj h=Yj z)by exact E.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Eh;exact(YI _ _ _ _ Ev Men)).
pose proof(Ycz8 en z _ C Ev)as(A&K).
assert(Ah:YF h child)by(unfold YF;rewrite(f_equal(@globals _ _)Eh:globals h=globals z),A,(f_equal(@globals _ _)Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eh:globals h=globals z),K,(f_equal(@globals _ _)Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(Yj h));rewrite Eh;refine(YtR _ en z _ _ _ Ev);change(empty_word(Yj en));now rewrite Entry).
pose proof(YetM h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
pose proof(proj2(YoY h u child rec v rv YrX handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand))as Keep.
split;[apply(Same u before Res);apply(Pass h u);[exact(Scratch _ h u _ Mh Foot Hand(fun w W=>Keep w(proj1(YfZw child rec w Fr Gap W))))|intros V H;exact(YfZt h u child rec v rv Mh Em Fr Ah Kh(V H)Arg Hand)|exact(Same z h Eh(Body _ Ev eq_refl))]|].
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YME h u child rec rv(proj1 Mh)Ah Kh Hand)))|].
change(mapped(Yj before));rewrite Res;exact(YI _ _ _ _ Hand Mh). }
destruct Work as(Gb&Kb&Mb);apply(Same last t End);apply(Pass before last);[|intros V H;exact(YfZu before last child rec ret Fr Kb(V H)Tail)|exact Gb].
destruct(YLn before last rec ret Kb Tail)as(Gl&Stores).
apply(Scratch Y6O before last(Some(panSem.Return ret))Mb);[|exact Tail|].
- split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_&Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_&Top&_);change(w2n child+280<=2965299200)in Top.
rewrite Yo in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros w W;destruct Stores as[E|(_&Keep)];[now rewrite E|exact(Keep w(proj2(proj1(YfZw child rec w Fr Gap W))))].
Qed.
End RegisteredStart.
End QbFp.
Module QbFq.
Import Qka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Ql7 QT QcQ Qav QiP QkC QmR QQ Qd2 QfT QJ QN Qo6 QG QlJ.
Open Scope N_scope.
Import Q1U Qci Qai Qar Qcn QaG QbJ QbK Qao Qab QjX Qag QkZ Qb5 QaH QZ.
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example driver_arenas_checked:forallb(YaF driver_mark YmW)(functions guestAst)=true/\ forallb(YaF driver_mark YjX)(functions guestAst)=true/\ excludes_site driver_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example startup_checked:excludes_site YEi neutral startup=true/\check_live false startup=true/\Yq8 startup/\ keeps_key(strlit "ev")Yb6e startup=true/\keeps_key(strlit "cur_cont")Yb6e startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma Yfa0 {F}(en mid:state 64 F)child rv:mapped en ->YF en child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->YF mid child.
Proof.
intros M A Run;destruct startup_checked as(_&_&_&Key&_).
exact(eq_trans(Yap _ _(proj1 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)A).
Qed.
Lemma Yfa1 {F}(en mid:state 64 F)rec rv:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(startup,en)=(Some(panSem.Return rv),mid) ->FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros M Cur Run;destruct startup_checked as(_&_&_&_&Key).
exact(eq_trans(Yap _ _(proj2 closed_active_frame)(startup,en)(proj1 M)Key _ _ Run)Cur).
Qed.
Theorem Yfa2 {F}(start en mid head:state 64 F)lower child rec rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head ->Yj head=Yj mid ->mapped en ->Ya7 en child rec ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->evaluate(startup,en)=(Some(panSem.Return rv),mid) -> (forall a,Yetj child a ->memory mid a=memory en a) ->Ycr head.
Proof.
intros M Base U P Head Cut Frame Me(Active&Cur&Empty&base&sp&cap&fp&top&B&S&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&Hi)Fr Low Gap Run Cells.
destruct driver_arenas_checked as(A&I&Init).
destruct(Yli driver_mark start head driver lower A I eq_refl eq_refl Init ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)M Base U P eq_refl Head Cut)as(h&fp1&top1& (_&Fp1&_) &Arenas).
destruct startup_checked as(No&Marks&Safe&Ke&Kc).
assert(Start:Yeq(w2n child)(globals en))by(exists fp,top;auto).
destruct(Y08 startup en mid(w2n child)_(proj1 Me)No Marks Safe Start Run Logic.I)as(fp2&top2&Fp2&Top2&Ordered).
pose proof(f_equal(@globals 64 F)Frame:globals head=globals mid)as G.
rewrite G in Fp1;rewrite Fp2 in Fp1;injection Fp1 as<-.
assert(Em:empty_word mid)by(exact(YtR _ en mid _ _ Empty Run)).
assert(W:forall i,List.In i[8;16;232] ->Yl mid child i=Yl en child i).
{ intros i In;apply Cells;exists i;auto. }
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya7(Yj head)child rec);rewrite Frame;change(Ya7 mid child rec).
split;[unfold YF;rewrite(Yap _ _(proj1 closed_active_frame)(startup,en)(proj1 Me)Ke _ _ Run);exact Active|].
split;[rewrite(Yap _ _(proj2 closed_active_frame)(startup,en)(proj1 Me)Kc _ _ Run);exact Cur|split;[exact Em|]].
exists base,sp,cap,fp2,top2;rewrite !W by(cbn;auto);unfold YbA in Arenas;intuition lia.
Qed.
End QbFq.
Module QbFr.
Import Qka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Ql7 QT QcQ Qav QiP QkC QmR QQ Qd2 QJ QN Qo6 QG.
Open Scope N_scope.
Import Qcn QaG QbJ Qao Qab QkZ QaH QY QZ Qk2 QR9 QbFq QmG QQa Qjr Qcl Qbu.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap:excludes_site YEi neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\Yq8(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yfa3 input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya7 head child rec ->YH child ->w2n rec+104<=w2n child ->YiQ head(Y8(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Ya7 last child rec.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run.
split;[exact(Yfa0 head last child ret M Ev Run)|split].
- exact(Yfa1 head last rec ret M Cur Run).
- split;[exact(YtR _ head last _ _ Em Run)|].
apply(Yf9U head last child Placed).
+intros a Field.
destruct(Yetk child rec a Fr Gap Field)as(Away&High).
refine(proj2(Y2R head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbu.Y8(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qcl.Ybt head child 112). }
assert(Q:YiQ en msg)by(change(YiQ(Yj en)msg);now rewrite Frame).
refine(YfX8 input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*destruct Field as(i&Off&Eq);right;exists i;split;[right|exact Eq].
destruct Off as[<-|[<-|[<-|[]]]];auto.
+destruct Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&Hi).
destruct child_start_cap as(Ex&Live&CapSafe).
assert(Init:Yeq(w2n child)(globals head))by(exists fp,top;auto).
destruct(Y08 _ head last _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost.
change(FLOOKUP(globals last)YZK=Some(ValWord f))in Fptr.
rewrite(Yb6f(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)in Fptr.
unfold YZK in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
exists fp,sp;intuition lia.
Qed.
End QbFr.
Module QbFs.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qao Qa3 Qoa Qa6 QaZ QJ Qk4 QaM Qaj Ql3 Qbm Qba.
Import alignment.
Import Qac QY Qar Qbu Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import QdH ProtectedGlobal Qau Qa8.
Import QdD QUa Qqp Qjr QbE1 QbFl QSx QeY.
Theorem Yfa4 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->YeZ s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybl s(Yh guestFn_frame_start)head/\ YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ YeZ head bs pl rows n bo arr tx log builder rootmsg fence first/\YgF head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymv s ->YiQ head(Y8(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YfRF input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yhl opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YfZo Ybl s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap St(YMF opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:Y8(memory head)child 112=cm).
{ unfold Y8;rewrite HighHead.
- unfold Yl in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdDR ready head cm(w2n child)Room ltac:(lia));[rewrite(YbJ _ _ _ _ R),(YbJ _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QbFs.
Module QbFt.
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
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import QQ Qah Qaf Qaw Qaq QbI Qch Qcv Qfj Qfe Qav Qg0 Qcj Qae Qdh Qyo Qag Qlb QeY QUD Qan.
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Example start_heap_checks:check_marks[]startup=true/\Yg5 startup=true/\ excludes_site YmH YmR startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Yfa5 input ctxt s0 k head last out bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)startup head ->YeZ head bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->evaluate(startup,head)=(Some(panSem.Return out),last) -> (forall hp,Yn head hp ->w2n hp<=scratchStart ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory head a) ->YeZ last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D Site Ix Floor Run Words.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(YB4 head bs pl rows n bo arr tx log builder msg fence first Ix)as(hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&Top&End&_) &_).
destruct start_heap_checks as(Marks&Pure&No).
destruct(Yh2 startup head last(w2n hp)out C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Span).
assert(Range:YgH head).
{ exists hp;split;[exact H|split;[|exact(conj Lim Al)]].
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base) (startup,head)Site Pure _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite Ptr in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YfZA head last bs pl rows n bo arr tx log builder msg fence first hp stop Ix H Ptr Align Span _ _ Dom Byte(Words hp H Lim)).
- exact(Yap _ _(proj1 Qdh.block_pointer_after_init)(startup,head)C eq_refl _ _ Run).
- exact(Yap _ _(proj1 Qyo.message_transaction_pointer)(startup,head)C eq_refl _ _ Run).
Qed.
End QbFt.
Module QbFu.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ Qk4 QaM Qaj Ql3 Qbm Qba.
Import alignment.
Import Qac QY Qar Qbu Qah QG QJ.
Import SourceSemantics Parameters.
Import Qcn Qbj QdH ProtectedGlobal Qau Qa8.
Import QdD Qqp Qjr QSx QeY QbFr QbFs Qyl.
  Theorem Yfa6 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybl s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->YjY ev rec tail ->YeZ s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydh s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ymv s ->exists head last out child cr,reached Ybl s(Yh guestFn_frame_start)head/\ YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ YeZ head bs pl rows n bo arr tx log builder rootmsg fence first/\ YgF head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ YiQ head(Y8(memory head)child 112) /\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\ Yx t=Yx last/\ Ya7 t child cr/\ (YeZ last bs pl rows n bo arr tx log builder rootmsg fence first ->Yder t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q.
destruct(Yfa4 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(head&last&out&child&cr&R&Fr&Sep&Low&Gap&Ih&Live&Body&End&_&Quiet).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
pose proof(Yfa3 input ctxt s0 k head last child cr out D At(path_mapped _ _ _ _ M At) (proj1 Live)Fr Gap(Quiet Q)Body)as Placed.
pose proof(YiI last t child cr End Placed)as St.
exists head,last,out,child,cr.
split;[exact R|split;[exact Fr|split;[exact Sep|split;[exact Low|split;[exact Gap|]]]]].
split;[exact Ih|split;[exact Live|split;[exact(Quiet Q)|split;[exact Body|split;[exact End|split;[exact St|]]]]]].
intro Il;split;[|exists child,cr;auto].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
pose proof(evaluate_invariants _ _ _ _ Body)as(Dl&_&Bl&_).
apply(lookup_handles_data last t bs pl rows n bo arr tx log builder rootmsg fence first Il End).
- rewrite Dl,Dt,(YbJ _ _ _ _ R);reflexivity.
- rewrite Bl,Bt,(reached_byte_order _ _ _ _ R);reflexivity.
Qed.
End QbFu.
Module QbFv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT Qav Qd2 QdC Qaj Qaf Qaq QacV QJ QN.
Local Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees Yk8).
Local Definition Yfa7 f:=existsb(fun k=>bool_decide(f=k))dispatch_callees.
Local Example dispatch_before_run_checked:forallb(YaF run_site Yfa7)(functions guestAst)=true/\ reached_prefix_check run_site Yfa7(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Yk8=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfa8 {F}(en caller:state 64 F)site args:code en=Yi ->reached Yk8 en site caller ->YN site(strlit "run_precompile")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:run_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct dispatch_before_run_checked as(Closed&Prefix).
refine(reached_prefix_sound run_site Yfa7(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)Yk8 en(fun s=>Yx s=Yx en) (fun s t Same Prior=>eq_trans Same Prior)_ _ Closed Yk8 Prefix en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(YdD _(@Yb3 F 3)p Pure u t outcome(YJ _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YJ _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(Yb3 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
End QbFv.
Module QbFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdu QbD Qaj QdC QZE QG QJ Qaf QN QT Qaq QY QaU Qbn QfZ QU1 Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qam Qjr QZ Q9d QbFv Qab Qk2 QaG QQ QbK QdZ.
  Definition Yfa9 {F} (head:state 64 F) (a:word 64) :=forall site s args ls rt r t,reached(Yh guestFn_frame_start)head site s ->YN site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args YhR ls rt ->Yx s=Yx head ->evaluate(YhR,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t a=memory s a.
Lemma YfaA {F}(head mid last:state 64 F)a r:code mid=Yi ->reached(Yh guestFn_frame_start)head Yk8 mid ->Yx mid=Yx head ->Yfa9 head a ->evaluate(Yk8,mid)=(r,last) ->YaZ r ->memory last a=memory mid a.
Proof.
intros C Site Data Word Run Flow.
set(P:=fun s:state 64 F=>memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;now rewrite(f_equal fst E:memory t=memory s). }
assert(Keep:Yej Yk8 mid P Yk8).
{ refine(YzA _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Ygp _ YbT8 p Q s t rr(YJ _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YJ _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbT8 _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(YhR,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args YhR ls rt)by(exists vs;auto).
pose proof(Yfa8 mid s p args C At Here)as Before.
unfold P in*. rewrite(Word p s args ls rt rr t(reached_trans _ _ _ _ _ _ Site At)Here Enter(eq_trans Before Data)Body Good);exact H. }
exact(Keep mid r last(reached_root _ _)eq_refl Run Flow).
Qed.
Theorem YfaB {F}(head last:state 64 F)child rec ret a:mapped head ->empty_word head ->YF head child ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Ye9 child rec a ->YiQ head(Qbu.Y8(memory head)child 112) ->Yfa9 head a ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->memory last a=memory head a.
Proof.
intros M Em Ev Cur Fr Gap Away Quiet Word Run.
refine(proj2(Y2R head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbu.Y8(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qcl.Ybt head child 112). }
assert(Q:YiQ en msg)by(change(YiQ(Yj en)msg);now rewrite Frame).
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8X en t child msg r C Active Ptr Q Good Body)as[(_&Same)|(mid&final&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t child msg r Active Ptr Body Good)as(Domain&_).
pose proof(YYN en child msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq YvA Yk8):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YvA Yk8)(YD9 en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached(Yh guestFn_frame_start)head Yk8 mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory final).
rewrite(YfaA head mid final a r(YJ _ _(proj1 M)_ _ Actual)Actual(eq_trans Same(f_equal(@Yx _)Frame))Word Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End QbFw.
Module QbFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qav Qd2 Qaq QacV QJ QN.
Import QfZ QrX Qbp QbH.
Local Definition names:=Eval vm_compute in call_closure 5000[](Qd2.callees YhR).
Local Definition allow f:=existsb(fun k=>bool_decide(f=k))names.
Local Definition off:=excludes_site YNR allow.
  Local Definition guarded(p:prog 64):bool:=match p with If _(Seq _(panLang.Return(panLang.Const _)))panLang.Skip=>true|_=>false end.
Local Fixpoint spine(p:prog 64):bool:=if off p then true else match p with|Seq a b=>spine a&&spine b&& (off b||guarded a) |If _ a b=>spine a&&spine b|Call(Some(_,None))f _=>allow f|_=>false end.
Local Example checked:forallb(YaF YNR allow)(functions guestAst)=true/\ spine YhR=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma unchanged {F} p(s t:state 64 F):guarded p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
intros G E;unfold guarded in G.
repeat match type of G with context[match ?x with _=>_ end]=>destruct x;try discriminate G end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval _ _)as[[[guardWord]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(_,_))as[[outcome|]after]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;congruence.
Qed.
Local Lemma origin {F} p:spine p=true ->forall(s:state 64 F)q t,code s=Yi ->reached p s q t ->YNR q=true ->t=s.
Proof.
pose proof(proj1 checked)as Closed.
induction p;intros Check st site fin C At Mark;cbn[spine]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU _ _ Closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try reflexivity;pose proof(YfB _ _ _ _ C Edge)as Cu;repeat rewrite andb_true_iff in Check.
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+rewrite(IHp2 R _ _ _ Cu Tail Mark).
apply orb_true_iff in Prefix as[Bad|Good].
*pose proof(YaU _ _ Closed _ _ _ _ Cu Bad Tail);congruence.
*eapply unchanged;eassumption.
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ Closed _ _ _ _ _ _ C E Check)as No end.
pose proof(YaU _ _ Closed _ _ _ _ Cu No Tail);congruence.
Qed.
Theorem YfaC {F}(en s:state 64 F)site f args:code en=Yi ->reached YhR en site s ->YN site f args ->YpT f=true ->s=en.
Proof.
intros Code Visit Called Name.
refine(origin _(proj2 checked)en site s Code Visit _).
destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Name.
Qed.
End QbFx.
Module QbFy.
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
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qrw Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK QZj QEW Qko.
Import QEw LinRel Qi7 SiteTracker QbEb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
      Definition sg:exp 64:=Cmp asm.NotLower(kv "len")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition SP {F}(nw:word 64)(u:state 64 F):= (forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw) /\ (forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\ (forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\ FLOOKUP(locals u)(strlit "len")=Some(ValWord nw).
Lemma SP_locals {F} nw(s u:state 64 F):locals u=locals s ->SP nw s ->SP nw u.
Proof. intros L;unfold SP;rewrite L;exact(fun x=>x). Qed.
Definition SI {F} nw(q:prog 64)(u:state 64 F):=SP nw u/\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Example s_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbFy.
Module QbFz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import Qab QQ.
Import QaP Qys QaU.
Import QaSH Qayh QCq QCB Qan QbFy QbEb QfO QU SiteTracker QJy Qko QEW.
Local Opaque evaluate Yi.
Local Example quiet_sha:YeY(strlit "sha256")=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YfaD {F}(s:state 64 F)src len dst body ls rt out a:mapped s ->YLm s YQ6 YTu ->QJ.entry_call s(strlit "sha256")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->w2n YG<=w2n a ->w2n a+8<=w2n out ->Ypf a s body ls.
Proof.
intros M G Call D Fit Above Below r t Run Flow.
pose proof(Ysy _ _ _ _ _ _(proj1 M)Call quiet_sha)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yj1(body,set_locals ls(dec_clock s))(proj1 M)Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbEb.entry3 s _ _ _ _ _ _ _ _ _ _(proj1 M)s_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "len")n)by reflexivity.
pose proof(YeRh en t n ret L Run)as Bound.
assert(N:Ya en(strlit "len")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
destruct(Ycdh en t YQ6 YTu out(w2n n)ret M G eq_refl N Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(_&Frame).
apply Frame;destruct sha_buffers_before_sponge as(A&B).
unfold YcdX,outside_bytes;repeat split;[right;lia|right;lia|left;exact Below].
Qed.
End QbFz.
Module QbG0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import Qab.
Import QaP Qaq Qaf Qae Qcf.
Import QU Qad SiteTracker QJy Qko QEW.
Local Opaque evaluate Yi.
Import QjN Qkm Qey.
Local Definition pre_sha:=Yh guestFn_pre_sha256.
Definition YfaE {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached pre_sha en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ low<=w2n hp<=scratchStart.
Lemma YfaF {F}(s t:state 64 F)body ls rt v hp:code s=Yi ->Yn s hp ->w2n hp<=scratchStart ->QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord hp/\w2n hp+32<=dimword 64.
Proof.
intros C Ptr High(vs& [= <-] &L&_)E.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdX entry t(n2w 32)v C eq_refl E)as(p&P&Size&Fit&V&_).
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
split;[exact V|assert(Room:scratchStart+32<=dimword 64)by(vm_compute;discriminate);lia].
Qed.
Theorem YfaG {F}(en s:state 64 F)low site args:code en=Yi ->YfaE en low ->lreach pre_sha en site s ->YN site(strlit "sha256")args ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here.
destruct(YmG _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(YmG _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(Ygc _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];discriminate Bad|].
destruct(YeE _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];discriminate Bad. }
assert(Seen:reached pre_sha en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)] (match Yh guestFn_pre_sha256 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yaa;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(Ygc _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(YfaF m fin ab al ar ret hp(YJ _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(Yjq(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
End QbG0.
Module QbG1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import QaG Qab Qac QQ.
Import QaP QrX Qys Qaq Qcf.
Import QCq QCB Qan QbA SiteTracker QJy Qko QEW QFT Qaa.
Local Opaque evaluate Yi.
Import QjN Qkm QrB Qbc QbFz QbG0.
Local Definition pre_sha:=Yh guestFn_pre_sha256.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem YfaH {F}(caller:state 64 F)args ls rt ev a low:mapped caller ->YLm caller YQ6 YTu ->QJ.entry_call caller(strlit "pre_sha256")args pre_sha ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n YG<=w2n a ->w2n a+8<=low ->YfaE(set_locals ls(dec_clock caller))low ->Ypf a caller pre_sha ls.
Proof.
intros M G Enter Active Fr Below Above Bound Floor r t Run Flow.
pose proof(proj1 M)as C.
assert(Name:YpT(strlit "pre_sha256")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeQf(fun _=>true)pre_sha en a C(checked_callee _ _ _ _ _ _ C Enter) (YeQj _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeQl caller s _ _ _ _ _ _ _ _ dst v ev a C Name Enter Active(YkG _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Ydb pre_sha en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_sha Yh guestFn_pre_sha256 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(Yb3 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YDE _ _ _ _ _ _ ev C Name Enter Active _ _(YkG _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeQw s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeQv s last(strlit "alloc")_ _ _ _ _ Cs ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(YfaG en s low _ _ C Floor R(conj eq_refl eq_refl))as(out&L&Low&Fit).
refine(YfaD s _ _ _ bd als art out a(path_mapped pre_sha en _ _ M(Yaa _ _ _ _ R))_ Invoke L Fit Above ltac:(lia)).
destruct G as(Gs&Gp);split.
*rewrite(YdNx(strlit "sha_st")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gs.
*rewrite(YdNx(strlit "sha_pad")12 pre_sha en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbG1.
Module QbG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaa.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QeZ QaY QaP Qo7 Qbb QpC CoreSites3 Qa1 QaD Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaHk Qdc QU QaY QaD Qa1 QaZ QaA QdO QbB Qef Qbb QpZ Qi7 QId Qaa QeZ Qayg.
Local Opaque Yi guestAst evaluate dispatcher.
Import QL6.
  Theorem YfaI {F}(s t:state 64 F)o i:code s=Yi ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->evaluate(YeRQ,s)=(None,t) ->forall a:word 64,(w2n a+8<=w2n o \/w2n o+20<=w2n a) ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite YeRa by lia;destruct(i<?5);reflexivity. }
unfold YeRQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as<-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YeRP,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfF YeRP eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya2 _ _ _ _ Row)as(v&Call&Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite YZc;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Yc43 _ _ _ _ _ little_word_decl ltac:(discriminate)Yc44 F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L&Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(y&Add& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in*.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition YfaJ(a h x pad o:word 64):=w2n h+40<=w2n a/\w2n x+128<=w2n a/\w2n pad+128<=w2n a/\(w2n a+8<=w2n o \/w2n o+20<=w2n a).
Lemma YfaK {F}(s t:state 64 F)h x pad o total ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o -> (total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRS,s)=(Some(panSem.Return ret),t) ->forall a,YfaJ a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah&Ax&Ap&Ao).
pose proof RG as(Gh&Gx&Gp).
destruct(YaE(discard "st_le64" _)_ s t ret eq_refl Run)as(u&St&R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yo;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yc43 _ _ _ _ _ st64_decl ltac:(discriminate)Yc46 F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu&Wu).
assert(RGu:YE9 u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaE(YeRR(rg "rmd_pad"))_ u t ret eq_refl R)as(v&First&More).
destruct(YeRX u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv&Wv).
assert(RGv:YE9 v h x pad)by exact(keep3(YeRR(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaE(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(YeRR(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)as(z&Second&Tail).
assert(SF:locals z=locals v/\code z=Yi/\memory z a=memory v a).
{ destruct(Yq9 _ _ _ _ Second)as[(w&_&_&Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(YeRX v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz&Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz&Cz&Wz).
destruct(YaE(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y&As&Tail2).
destruct(YcZ _ _ _ _ As)as(val&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(QaA.YdA YeRQ _ _ t ret(fun x0 y0 v0 X=>YfF YeRQ eq_refl x0 y0 _ X)Tail2)as(w&Out&Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(YfaI(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(Yp4 _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma YfaL {F}(s t:state 64 F)h x pad o r ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRT,s)=(Some(panSem.Return ret),t) ->forall a,YfaJ a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct(YaE(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YQr s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaE copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YE9 u h x pad)by(unfold YE9;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(QeZ.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YE9 v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(Yig _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Yb9T _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yo;lia).
destruct(YF4 _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaE(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)YeRS head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")o).
{ destruct(Yq9 _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcZ _ _ _ _ A)as(y& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YE9 q h x pad)by(unfold YE9;rewrite Gq,Gz;exact RGv).
pose proof(YfaK q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_&_&Ap&_).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem YfaM {F}(s t:state 64 F)h x pad o n ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(Yh guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,YfaJ a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct rmd_shape as(c0&c1&c2&c3&c4&Sh);rewrite Sh in E.
pose proof Ab as(Ah&_&_&_).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yo;lia).
destruct(YeRV s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1&E1&L1&G1&C1&W1).
destruct(YeRV u1 _ _ _ _ _ _(w2n h+40)C1(YeRW u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2&E2&L2&G2&C2&W2).
destruct(YeRV u2 _ _ _ _ _ _(w2n h+40)C2(YeRW u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3&E3&L3&G3&C3&W3).
destruct(YeRV u3 _ _ _ _ _ _(w2n h+40)C3(YeRW u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4&E4&L4&G4&C4&W4).
destruct(YeRV u4 _ _ _ _ _ _(w2n h+40)C4(YeRW u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5&E5&L5&G5&C5&W5).
assert(RG5:YE9 u5 h x pad)by(unfold YE9;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold YeRU in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdA YeRO _ head fin ret(fun x0 y v X=>YfF YeRO eq_refl x0 y _ X)Phase)as(z&Blocks&After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(YeRM head z(strlit "n")(strlit "ripemd160_block") [rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YeRZ head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&RGz&Keys&Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(YfaL b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_&Ax&_&_).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QbG2.
Module QbG3.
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
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK QZj QEW Qko.
Import QEw LinRel Qi7 SiteTracker QbEb.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate dispatcher.
Definition rS:=[strlit "rmd_f";strlit "rmd_k";strlit "rmd_kp"].
    Definition rh:exp 64:=Var Global(strlit "rmd_h").
Definition rpad:exp 64:=Var Global(strlit "rmd_pad").
Definition rg1:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 64)]).
Definition rLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[kv "p";kv "i"]]) (Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 64)])).
Definition rW1:prog 64:=While rg1 rLb.
Definition rg2:exp 64:=Cmp asm.Less(kv "i")(panLang.Const(n2w 5)).
Definition rL2:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "st_le32")[Op asm.Add[kv "out";Panop Mul[kv "i";panLang.Const(n2w 4)]];panLang.Load One(Op asm.Add[rh;Panop Mul[kv "i";panLang.Const(n2w 8)]])]) (Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])).
Definition rW2:prog 64:=While rg2 rL2.
Definition rIt:prog 64:=If(Cmp asm.NotLower(kv "rem")(panLang.Const(n2w 56)))(Assign Local(strlit "total")(panLang.Const(n2w 128)))panLang.Skip.
Definition rT:prog 64:=Seq rIt(Seq(panLang.Call(Some(None,None))(strlit "st_le64")[Op asm.Sub[Op asm.Add[rpad;kv "total"];panLang.Const(n2w 8)];panLang.Shift ast.Lsl(kv "n")(panLang.Const(n2w 3))]) (Seq(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;rpad]) (Seq(If(Cmp asm.Equal(kv "total")(panLang.Const(n2w 128)))(panLang.Call(Some(None,None))(strlit "ripemd160_block")[rh;Op asm.Add[rpad;panLang.Const(n2w 64)]])panLang.Skip) (Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq rW2(panLang.Return(panLang.Const(n2w 0)))))))).
Definition rR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[rpad;panLang.Const(n2w 128)]) (Seq(panLang.Call(Some(None,None))(strlit "memcpy")[rpad;Op asm.Add[kv "p";kv "i"];kv "rem"]) (Seq(StoreByte(Op asm.Add[rpad;kv "rem"])(panLang.Const(n2w 128)))(Dec(strlit "total")One(panLang.Const(n2w 64))rT))).
Definition rB:prog 64:=Seq(panLang.Store rh(panLang.Const(n2w 1732584193))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 8)])(panLang.Const(n2w 4023233417))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 16)])(panLang.Const(n2w 2562383102))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 24)])(panLang.Const(n2w 271733878))) (Seq(panLang.Store(Op asm.Add[rh;panLang.Const(n2w 32)])(panLang.Const(n2w 3285377520))) (Dec(strlit "i")One(panLang.Const(n2w 0))(Seq rW1(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])rR))))))).
Definition RP {F}(nw:word 64)(u:state 64 F):= (forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<64) /\ (forall v,FLOOKUP(locals u)(strlit "total")=Some v ->v=ValWord(n2w 64) \/v=ValWord(n2w 128)) /\ FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Definition Pi {F}(nw:word 64)(u:state 64 F):=forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw.
Definition rcls(q:prog 64):nat:=match q with|Seq(While(Cmp asm.Less _ _)_)_=>1|While(Cmp asm.Less _ _)_=>1|Seq(panLang.Call _ f _)(Assign _ _ _)=>if bool_decide(f=strlit "st_le32")then 2 else 0|panLang.Call _ f _=>if bool_decide(f=strlit "st_le32")then 2 else 0|Assign _ _(Op asm.Add[_;panLang.Const k])=>if w2n k=?1 then 3 else 0|panLang.Return _=>3|_=>0 end.
Definition RI {F} nw(q:prog 64)(u:state 64 F):=RP nw u/\(rcls q=0%nat ->Pi nw u) /\ (rcls q=1%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<=5) /\ (rcls q=2%nat ->exists w,FLOOKUP(locals u)(strlit "i")=Some(ValWord w) /\w2n w<5) /\ (is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+64).
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Example r_decl:FLOOKUP Yi(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbG3.
Module QbG4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import Qab.
Import QaP Qys QaU.
Import QbEb QfO QU QbA SiteTracker QJy Qko QEW.
Local Opaque evaluate Yi.
Import QL6 QbG2 QbG3 Qacx.
Local Example quiet_rmd:YeY(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfaN {F}(s:state 64 F)src len dst body ls rt out a h x pad:code s=Yi ->YE9 s h x pad ->QJ.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->Ypf a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(Ysy _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yj1(body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs&Args&_).
destruct(QbEb.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)as(p&n&o& -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:Ya en(strlit "n")n)by reflexivity.
assert(N:Ya en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(YfaM en t h x pad out(w2n n)ret M G eq_refl N(w2n_lt n)_ _ Fit Run a _);[lia|lia|].
unfold YfaJ;auto.
Qed.
Lemma YfaO {F}(s:state 64 F)body ls rt out a:code s=Yi ->Ya s(strlit "out")out ->QJ.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->Ypf a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in O;rewrite O in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(YhE _ en a C(YdAT en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)(or_introl Before)) (_,en)(reached_root _ _)Ch r t Run).
Qed.
End QbG4.
Module QbG5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import QaG Qab.
Import QaP QrX Qys Qaq Qaf Qae Qcf.
Import QU QbA SiteTracker QJy Qko QEW QFT Qaa.
Local Opaque evaluate Yi.
Import QjN Qkm Qey QrB Qbc QbG0 QL6 QbG4.
Local Definition YfaP:=Yh guestFn_pre_ripemd160.
Definition YfaQ {F}(en:state 64 F)low:Prop:=forall z y sh xs tail,reached YfaP en(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ low<=w2n hp<=scratchStart.
Theorem YfaR {F}(en s:state 64 F)low site args name:code en=Yi ->YfaQ en low ->lreach YfaP en site s ->YN site name args ->(name=strlit "memzero" \/name=strlit "ripemd160") ->exists out,Ya s(strlit "out")out/\low<=w2n out/\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(YmG _ _ _ _ _ _ _ R)as[(-> &_)|(v&E&Sh&A)];[contradiction|].
destruct(YmG _ _ _ _ _ _ _ A)as[(-> &_)|(v1&E1&Sh1&B)];[contradiction|].
destruct(Ygc _ _ _ _ _ _ _ _ B)as[(-> &_)|(bd&ls&rt&val&u&Enter&Run&Sv&Sr&SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(YeE _ _ _ _ _ SeqAt)as[(-> &_)|[Left|(m&Pay&Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached YfaP en(DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)] (match Yh guestFn_pre_ripemd160 with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end))m).
{ apply Yaa;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp&Ptr&Low&High).
destruct(Ygc _ _ _ _ _ _ _ _ Alloc)as[(-> &_)|(ab&al&ar&ret&fin&Ent&Eval&_&_&Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(YfaF m fin ab al ar ret hp(YJ _ _ C _ _ Seen)Ptr High Ent Eval)as(-> &Fit).
exists hp;split;[|auto].
unfold Ya;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(Yjq(strlit "out")root _ _ _ ltac:(vm_compute;reflexivity)Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root(start:state 64 F)b en p s:act(fun _=>true)root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.
Theorem YfaS {F}(caller:state 64 F)args ls rt ev a low h x pad:code caller=Yi ->YE9 caller h x pad ->QJ.entry_call caller(strlit "pre_ripemd160")args YfaP ls rt ->YF caller ev ->YH ev ->w2n a<w2n ev ->w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->YfaQ(set_locals ls(dec_clock caller))low ->Ypf a caller YfaP ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.
assert(Name:YpT(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in*.
refine(YeQf(fun _=>true)YfaP en a C(checked_callee _ _ _ _ _ _ C Enter) (YeQj _ _ _ _ _ _ C Name Enter)_ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[YfaP Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(YeQl caller s _ _ _ _ _ _ _ _ dst v ev a C Name Enter Active(YkG _ _ _ _ _ _ _ At)Fr(or_introl Below)_ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(Ydb YfaP en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[YfaP Yh guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+intros res last Eval _;destruct Invoke as(vs&_&L&_);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(Yb3 3(strlit "words_of")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals als(dec_clock s))last res Cs Eval)).
+pose proof(YDE _ _ _ _ _ _ ev C Name Enter Active _ _(YkG _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(YeQw s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(destruct Fr as(_&Roof&_);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+intros res last Eval _;exact(YeQv s last(strlit "alloc")_ _ _ _ _ Cs ltac:(vm_compute;reflexivity)Invoke Eval a).
+destruct(YfaR en s low _ _(strlit "memzero")C Floor R(conj eq_refl eq_refl)(or_introl eq_refl))as(out&L&Low&Fit).
exact(YfaO s bd als art out a Cs L Invoke Fit ltac:(lia)).
+destruct(YfaR en s low _ _(strlit "ripemd160")C Floor R(conj eq_refl eq_refl)(or_intror eq_refl))as(out&L&Low&Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply Yo;lia).
refine(YfaN s _ _ _ bd als art(out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia)H X P ltac:(lia)).
*destruct G as(Gh&Gx&Gp);split;[|split].
-- rewrite(YdNx(strlit "rmd_h")12 YfaP en _ _ C ltac:(vm_compute;reflexivity)R);exact Gh.
-- rewrite(YdNx(strlit "rmd_x")12 YfaP en _ _ C ltac:(vm_compute;reflexivity)R);exact Gx.
-- rewrite(YdNx(strlit "rmd_pad")12 YfaP en _ _ C ltac:(vm_compute;reflexivity)R);exact Gp.
*unfold Ya in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbG5.
Module QbG6.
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
Import QT QN QJ Qao.
Open Scope N_scope.
Import Qab.
Import QaP.
Import Qko QL6.
Local Opaque evaluate.
Import Qvk Qag.
  Definition YHZ {F}(s:state 64 F)(limit:N):Prop:=forall g c v,List.In(g,c) [(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.
Local Lemma YfaT g c:List.In(g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->List.In(g,c)statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.
Theorem YfaU {F} root(start:state 64 F)p s lo hi:code start=Yi ->root_keeps root=true ->reached root start p s ->YHZ start lo ->lo<=hi ->YHZ s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(YfaT g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(Yai _ _(YHI g c Member)_ _ _ _ C(Keeps(g,c)Member)R))in G.
exact(N.le_trans _ _ _(Buffers g c v I G)Le).
Qed.
Lemma YfaV {F}(s:state 64 F) (a:word 64)h x pad:YHZ s(w2n a) ->YE9 s h x pad ->w2n h+40<=w2n a/\ w2n x+128<=w2n a/\ w2n pad+128<=w2n a.
Proof.
intros Rooms(H&X&P);split;[|split].
- exact(Rooms _ 40 _(or_intror(or_introl eq_refl))H).
- exact(Rooms _ 128 _(or_introl eq_refl)X).
- exact(Rooms _ 128 _(or_intror(or_intror(or_introl eq_refl)))P).
Qed.
End QbG6.
Module QbG7.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFN Qko Qag Qdu Qaj Qbn QJ Qaf QN QT Qcr Qad Qae QfO QaU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F)key span value:evaluate(Ymg key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold Ymg in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.
  Definition YfaW {F}(s:state 64 F)key span floor:Prop:=exists hp,Yn s hp/\floor<=w2n hp<=w2n Yy/\ forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.
Local Definition no_calls(_:funname):=false.
Local Lemma YfaX key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.
Definition cursor_leaf key span(q:prog 64):bool:= (keeps_key key no_calls q&&keeps_key(strlit "heap_ptr")no_calls q) ||match gapat q with|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") && (bool_decide(g<>key) || (span<=?w2n n)) |_=>false end.
Theorem YfaY {F} p(s t:state 64 F)key span floor ret:key<>strlit "heap_ptr" ->code s=Yi ->Ye8(cursor_leaf key span)no_calls p=true ->YfaW s key span floor ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YfaW t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall(x y:state 64 F),Yx y=Yx x ->YfaW x key span floor ->YfaW y key span floor).
{ intros x y Eq;unfold YfaW,Yn;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(YzA p s(fun st=>YfaW st key span floor)Same(cursor_leaf key span)no_calls _ _ p Check s _ t(reached_root _ _)Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At(hp&Ptr& (Low&High) &Old)E Flow.
pose proof(YJ _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K&H).
exists hp;unfold Yn;rewrite(Yap _ _(YfaX _) (q,x)Cx H _ _ E), (Yap _ _(YfaX _) (q,x)Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh&Size);apply bool_decide_spec in Fresh.
pose proof(Ydhk q g(Const w)A)as ->.
replace w with(n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[YaZ QaU.Yah]in Flow;try contradiction.
+exact(False_rect _(allocated_statement_has_no_return x y g(w2n w)value E)).
+subst tag;exfalso;exact(Yj1(Ymg g(w2n w),x)Cx ltac:(vm_compute;reflexivity)_ _ E exc eq_refl).
+destruct(Ytr x y g(w2n w)hp Cx Ptr High(w2n_lt w)E)as(Grow&Max&_&G).
exists(Yab hp(n2w(w2n w)));split.
*unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
*split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as<-;apply orb_true_iff in Size as[Bad|Fits].
++apply bool_decide_spec in Bad;congruence.
++apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End QbG7.
Module QbG8.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko Qdu QJ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbG7 QbG6 QaA.
Definition YYy:= [(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition YfaZ:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition Yfaa:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].
Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&Ye8(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)YYy.
Local Example init_checks:checks(Yh guestFn_ripemd160_init)=true/\ checks(Yh guestFn_blake2_init)=true/\ FLOOKUP Yi(strlit "ripemd160_init")=Some([],(Yh guestFn_ripemd160_init,One)) /\ FLOOKUP Yi(strlit "blake2_init")=Some([],(Yh guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfab {F}(s:state 64 F)floor:Prop:=exists hp,Yn s hp/\floor<=w2n hp<=w2n Yy/\YHZ s(w2n hp).
Lemma Yfac {F}(s:state 64 F)floor: (forall key span,In(key,span)YYy ->YfaW s key span floor) ->Yfab s floor.
Proof.
intros All.
destruct(All _ _(or_introl eq_refl))as(hp&Ptr&Bound&_).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q&Hq&_&Keep).
unfold Yn in Ptr,Hq;rewrite Ptr in Hq;injection Hq as<-;exact(Keep v G).
Qed.
Local Lemma init_call {F}(s t:state 64 F)f p floor:code s=Yi ->checks p=true ->FLOOKUP Yi f=Some([],(p,One)) ->Yfab s floor ->evaluate(Call(Some(None,None))f[],s)=(None,t) ->Yfab t floor.
Proof.
intros C Check D(hp&Ptr&Bound&Rooms)Run.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&u& [= <-] &Look&Body&_& ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
apply Yfac;intros key span I.
pose proof(proj1(forallb_forall _ _)Check(key,span)I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff&K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(YfaY p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.
Theorem Yfad {F}(s u t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->YHZ s(w2n hp) ->evaluate(YfaZ,s)=(None,u) ->evaluate(Yfaa,u)=(None,t) ->Yfab t(w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr&Cb&Dr&Db).
refine(init_call u t _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)Cb Db _ B).
refine(init_call s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End QbG8.
Module QbG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qan QlY QlJ QbI QkC Qaq Qch.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qch Qaq QbI Qav Qae Qfe.
Import alignment.
Import Qan QlY QaS Qpa Qfj Qfc.
Import QGt QbG8 QbG6 QuP Qvk Qt1 Qgy.
Local Definition before_ripe:=fst(split_sequence 6 YFi).
Local Definition from_ripe:=snd(split_sequence 6 YFi).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaF YI4 YRE)(functions guestAst)=true/\ init_spine YI4 YRE 6 YFi=true/\ init_spine YI4 YRE 2 from_ripe=true/\ forallb(YaF ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYy=true/\ excludes_site YmH YmR after_blake=true/\ check_marks[]after_blake=true/\Yg5 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yqc)) && (snd gc<=?w2n YG))YYy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaZ.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem Yfae {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYy ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YI4 p=true ->reached Yqc s p u ->exists hp,Yn u hp/\YHZ u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YcSO YgB _ s u p(proj1 M)eq_refl eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YcSO Ynl _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcSO YnR _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(YbdV _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRt 6 YFi c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnQ YFi c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYy ->In(key,span)statT).
{ unfold YYy,statT;cbn[In];tauto. }
assert(Initial:YHZ d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yqc),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHI _ _(Members _ _ I)) (fst(split_sequence 9 Yqc),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(YbdV _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq YfaZ(Seq Yfaa panLang.Skip),d)=(None,e))in Both.
destruct(Ya2 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya2 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfad d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRt 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnQ after_blake last(w2n he)Ce _ YI4(proj2 block_record_floor_checks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaU _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yai _ _(YHI _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
End QbG9.
Module QbGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 QbP QbF QgN QaA Qak QQ QY Qdm QaX QG Qae Qad.
Import SourceSemantics.
Import Qah Qfc QaT Qbp QG.
Import QbG9 QbG8 QbG6 Qvk QrX QlG Qaw QGt Qcr Qan QnX QaD QfA Qfl.
Local Opaque guestAst Yi evaluate.
Theorem Yfaf input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YQj u ->exists hp,Yn u hp/\w2n YG<=w2n hp<=w2n Yy/\YHZ u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(YcSP s u YQj M Base eq_refl Path)as(hp&Ptr&Bound).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYy ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYy in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(YbfA key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Yfae entry u YQj M Base Zero eq_refl Tail)as(q&Hq&Room).
unfold Yn in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as<-;exists hp;auto.
Qed.
Theorem Yfag input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YeH st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\ w2n YG<=w2n bs/\YHZ st(w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
destruct(Yfaf input ctxt s0 k u D Creation)as(bs&Ptr& (Low&High) &Rooms).
pose proof(YJ _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaE(Ymg(strlit "bs")80)YCo u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yap _ _(proj1 QnX.block_pointer_after_init) (YCo,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps YQj=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yap _ _(YHI _ _ Member)(YQj,u)Cu(Checked(key,span)Member)_ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End QbGA.
Module QbGB.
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
Import QT QG QJ Qao.
Open Scope N_scope.
Import Qab.
Import QaP.
Import Qko.
Local Opaque evaluate.
Import Qvk.
Import Qbg Qa7.
Local Definition Yfah(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition Yfai:=outside_names(List.map strlit["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:forallb(cut_entry Yea Yfah Yfai)(functions guestAst)=true/\ Yfu Yea Yfah Yfai QG.entry_call=true/\ Yfu Yea Yfah Yfai(Yh guestFn_op_staticcall)=false/\ Yfu Yea Yfah Yfai(Yh guestFn_op_delegatecall)=false/\ root_keeps YeH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbGB.
Module QbGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP QrB Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qad Qax Qbw SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 QId Qko QrB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX QD6 Qbw Qax Qad.
Local Opaque Yi guestAst evaluate dispatcher.
  Section Separated.
Variable cell:word 64.
Definition Ylz(H:N)(p:word 64)(n:N):Prop:=w2n p+n<=H/\ (w2n p+n<=w2n cell \/w2n cell+8<=w2n p).
Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->Ylz H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->Ylz H p c.
Lemma Yfaj {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma Yfak {F} H env(s:state 64 F)e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->Ylz H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhE _ _ _ P)as(r&I&Le);destruct(YdhD s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Ylz in*;rewrite Wa by lia;lia.
Qed.
Lemma Yfal {F} H stat(s:state 64 F)e n a:H<dimword 64 ->sepG H stat s ->YdhH stat e n=true ->eval s e=Some(ValWord a) ->Ylz H a n.
Proof.
intros Hd O P E;unfold YdhH in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(YdhE _ _ _ P)as(r&I&Le);destruct(YdhG s e x c a Pf E)as(p&Lp&Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold Ylz in*;rewrite Wa by lia;lia.
Qed.
Theorem Yfam {F}(s:state 64 F)x i(p iv k a:word 64)b n H:H<dimword 64 ->FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->Ylz H p(b*w2n k) -> (eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->Ylz H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold Ylz in*;destruct(Ydh9 s i iv k Li)as(M1&M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(YJH _ _ _ _ E)as(aa&bb&A1&B1&Ed);injection Ed as ->;cbn[eval]in A1;rewrite Lx in A1;injection A1 as<-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as<-.
- rewrite wadd by(rewrite YZc by exact Mk;nia);rewrite YZc by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite YZc by exact Mk;nia);rewrite YZc by exact Mk;nia.
Qed.
Lemma Yfan {F}(s:state 64 F)H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie[]E=Some(lo,hi) ->hi*w2n k<=r ->eval s b=Some(ValWord pb) ->Ylz H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->exists w,val=ValWord w/\Ylz H w(r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold Ylz in*.
destruct(YJH _ _ _ _ Ev)as(pa&mb&Ea&Mb& ->);rewrite Eb in Ea;injection Ea as<-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydhn ie[]s Ii(YtF s)E lo hi ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YZc by exact Mk';lia);rewrite YZc by exact Mk';lia.
Qed.
Theorem Yfao {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yi ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] -> (exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\Ylz scratchStart p(w2n nv).
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Low&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdX(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|].
unfold Ylz;change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
End Separated.
End QbGC.
Module QbGD.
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
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 Qey QcV Qr0 Qrw Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX QD6.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGC.
  Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
  Variable ispec:funname->list(nat*(N*N)).
Lemma Yfap {F} H env ix(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->YQY stat env ix e n=true ->eval s e=Some(ValWord a) ->Ylz cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(Yfal cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(Yfak cell H env s e n a Hd O P E)|].
unfold YdhM in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln&Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] &Ib&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(YdhE _ _ _ Q2)as(r&Ir&Le).
pose proof(YdhL e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(YJH _ _ _ _ E)as(aa&bb&A1&B1&_);cbn[eval]in A1;cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p&iv&Lx&Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(Yfam cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold Ylz in*;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma Yfaq {F} H env(s:state 64 F)x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(Yfaj cell H env _ s _ O);intros k K;apply Yhf;exact(Ys1 x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as ->.
destruct(YdhD s e0 y c p0 Pf Ev)as(p&Lp&Wa);pose proof(O _ _ _(YdhB _ _ _ Ag)Lp)as Bd.
unfold Ylz in*;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as ->.
destruct(YdhG s e0 g c p0 Gf Ev)as(p&Lp&Wa);pose proof(Og _ _ _(YdhB _ _ _ Ag)Lp)as Bd.
unfold Ylz in*;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F)y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(Yfaj cell H env _ s _ O);intros k K;apply Yhf;exact(Ys1 y k K)).
pose proof(Yfaq H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(YeOw e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie[]E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(YJH _ _ _ _ Ev)as(pa&mb&Ea&_&_).
assert(Rb:Ylz cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(YdhB _ _ _ Ag)Ea)|exact(O _ _ _(YdhB _ _ _ Ag)Ea)]. }
destruct(Yfan cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w&Q&B);injection Q as ->;exact B.
Qed.
Lemma Yfar {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(Yfap H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma Yfas {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->inS f=true/\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si&A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfap H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie[]x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhf;exact(Ys1 x k K).
+exact(Ydi4[]s x e0 val ie Ii(YtF s)H0).
+exact(YFP se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[tauto|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydhz[](p,s)ie None u eq_refl Ii(YtF s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YGn(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YtF s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s _ O);intros k K;reflexivity.
+exact(YdhP g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YtF s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(Ydhv _ 7 J Cl),!YdNl;exact A|split;[|split;[|split]]]; [apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |refine(Ydhs _ _ u Cl(Ydhz[](p,dec_clock s)(refT[]g J)r u eq_refl _(YtF _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YtF s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(YdhR se s _ key So);intros x N;rewrite Yhf by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFP se _ key sh val So' Hs)end. }
3:{ apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(YdhC s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfao cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-;unfold Ylz in*;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->Yj6 de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(YdhK se s dv v n So V Vs);exact(Yfap H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(Yfap H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F)f args bd ls rt:H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckI isW wreq spec inS stat ispec f=true -> (forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkI isW wreq spec inS stat ispec(params f)(env0 spec f)[] (ie0 ispec f)bd=true/\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQ2 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhb;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhe _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhc ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhd _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQ2 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQ2 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhe _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma Yfat {G}(x:state 64 G):iok[]x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(Yfat _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok&Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeOv in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Ydhn ie[]s Iip(YtF s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(Yfas H env _ f args s Hd Cok Wf Op Oix(HGall p s(YkG isW rb start _ _ _ _ A)))as(Si&Bds).
pose proof(YJ _ _ C _ _(YkG isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkG isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkG isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yj6 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(Yfar H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(YkG isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End QbGD.
Module QbGE.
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
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QbEU Qym QZj QrX QEW Qko Qav QAy Qf2.
Open Scope N_scope.
  Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(YfUD f) |_=>false end.
Definition Yfau:=filter(fun it=>negb(YfUD(fst it)))YfU8.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))Yfau))end.
Definition Yfav:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f&&negb(YfUD f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(YfU7 f Yfav).
Local Example b4_marked_ok:forallb(YaF hard4_call hard4_allowed)(functions guestAst)=true/\ excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\YpT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfaw args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma Yfax args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma Yfay f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGE.
Module QbGF.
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
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw Qag CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QqD QDK QbEU Qym QZj QD6 Qvk QrX QEW QFT Qko Q3p Qayb Qav QAy Qf2.
Open Scope N_scope.
Import QbGC QbGD QIA QbG6.
Definition Yfaz:renv:=[(strlit "b2_v",128)].
Import Q6v QbGE.
Lemma Yfb0 {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memcpy")args bd ls rt ->wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfUA args rs W)as(d&sr&n&w& -> &Cv& ->);destruct ProofBatch0084.QbEU.helper_decls as(_&_&Dc).
destruct(Ydv s _[d;sr;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(Ydv s _[d;sr;n]_ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len&_&El&Hl).
rewrite(YdhC s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbEU.scratch_room2.
refine(YdMo _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Definition Yfb1 f:=YfU5 f||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(Yfb1 f) |_=>false end.
Local Example separated_blake_checks:chkI isW3 wreq3 b2sp inB Yfaz b2isp[] [] [] [] (bodyof b2R)=true/\ forallb(fcheckI isW3 wreq3 b2sp inB Yfaz b2isp)b2S=true/\ root_keeps(bodyof b2R)=true/\YpT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(YaF hard4_call hard4_allowed)(functions guestAst)=true/\ excludes_site hard4_call hard4_allowed(bodyof b2R)=true/\YpT b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F)cell:code en=Yi ->YHZ en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart Yfaz s.
Proof.
intros C Rooms Low q s At g c v[Eq|[]]G;injection Eq as<- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yai _ _(YHI _ _ Member)_ _ _ _ C(K _ Member)At))in G.
pose proof(Rooms(strlit "b2_v")128 v(or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold Ylz;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB Yfaz b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Theorem Yfb2 {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller b2R args(bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->w2n c<=scratchStart ->let en:=set_locals ls(dec_clock caller)in YHZ en(w2n c) -> (forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yft(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl&X&Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart[]en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfJM isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exact(YeQl caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actI_store c isW3 wreq3 b2sp inB Yfaz b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB Yfaz b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
destruct(YfU5 f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(YkG _ _ _ _ _ _ _ A))as Evs.
exact(YfU6 s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeQu s f args' bd ls' rt' Cs Hh En c).
+destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
*apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB Yfaz b2isp scratchStart(bodyof b2R)en[] []Ce Hd(N.le_refl _)HAall Root(b2HG en c Ce Rooms Low)Empty(sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs&Wq&Rg).
rewrite Yfaw in Wq;exact(Yfb0 s args' bd ls' rt' rs c Cs En Wq Rg).
*exfalso;pose proof(YaU hard4_call hard4_allowed Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold Yfb1 in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End QbGF.
Module QbGG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QqD QDK QbEU QZj QEW Qko Q3p Qav QAy Qf2.
Open Scope N_scope.
Import QbGC QIA Qacx.
Lemma Yfb3 {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "memzero")args bd ls rt ->wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfU9 args rs W)as(d&n&w& -> &Cv& ->);destruct ProofBatch0084.QbEU.helper_decls as(_&Dz&_).
destruct(Ydv s _[d;n]bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
destruct(Ydv s _[d;n]_ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite(YdhC s n w Cv)in El;injection El as<-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit&Gap);pose proof ProofBatch0084.QbEU.scratch_room2.
refine(YdAT _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem Yfb4 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEU.sb_ok as(Root&Fl&Cl&X);destruct ProofBatch0084.QbEU.helper_decls as(Ds&_).
destruct(Ydv s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark sbS Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJM sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark sbS Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeL1 sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeL2 sbW sbreq sbspec sbS[]scratchStart(w2n c+8)_ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem Yfb5 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEU.sb32_ok as(Root&Fl&Cl&X);pose proof ProofBatch0084.QbEU.sb32_decl as Ds.
destruct(Ydv s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp/\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo(w2n c+8) []u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo(w2n c+8) [(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfJM sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark sbS32 Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+exact(YeL1 sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeL2 sbW sbreq sbspec sbS32[]scratchStart(w2n c+8)_ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End QbGG.
Module QbGH.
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
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK QZj QEW Qko.
Open Scope N_scope.
Import QIA.
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp/\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0[]rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem Yfb6 b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a/\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(YeL0 isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)as(se&env&ix&Ap&Op&Olp&Oip&Sp).
pose proof(YdhX isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(YkG isW rb start _ _ _ _ A)as R.
split.
- exact(YeKr stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(YdhN isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End QbGH.
Module QbGI.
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
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QqD QDK QbEU QZj QrX QEW QFT Qko Q3p Qav QAy Qf2.
Open Scope N_scope.
Import QbGC QIA QbGF QbGG QbGH.
  Theorem Yfb7 {F}(caller:state 64 F)r args ls rt ev c:In r closed ->YpT r=true ->code caller=Yi ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yft(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0084.QbEU.hard2_closed as(Hc2&Xs).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(YfJM isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exact(YeQl caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
+exact(YeL1 isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdxI r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdxH r Ir)b0 e0 de dv s dst v A K D V c(N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(YeL2 isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdxI r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdxH r Ir)b0 e0 de dv s dst A D c(N.le_refl _)E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
destruct(YfU5 f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(YkG _ _ _ _ _ _ _ A))as Evs.
exact(YfU6 s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(YeQu s f args' bd ls' rt' Cs Hh En c). }
destruct(Yfb6 isW1 wreq1 spT(fun g=>memb g(rootS r)) []scratchStart(w2n c+8) (bodyof r)en[] []Ce Hd(N.le_refl _)HAall(YdxI r Ir) (okG0 r scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en) (YdxH r Ir)b0 e0 p s f args' A Here Wf)as(rs&Wq&Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Ylz;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(Yfb3 s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(Yfb0 s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(YfUC args' rs Wq)as(d&v& -> & ->);pose proof ProofBatch0084.QbEU.sb32_decl as Ds.
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfb5 s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+apply bool_decide_spec in Bs;subst f.
destruct(YfUB args' rs Wq)as(d&v& -> & ->);destruct ProofBatch0084.QbEU.helper_decls as(Ds&_).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfb4 s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(YaU YfUE YfUH Hc2 _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfUE]in M;unfold YfUD in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End QbGI.
Module QbGJ.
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
Import QT QJ Qao.
Open Scope N_scope.
Import Qab.
Import QaP QrX Qf2.
Import Qko.
Local Opaque evaluate.
Import QZj.
Definition Yfb8:=List.map strlit["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb(fun f=>existsb(fun k=>bool_decide(f=k)) (Qf2.closed++Yfb8++List.map strlit["pre_blake2f";"pre_ripemd160";"pre_sha256"]))YeOd=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfb9 f:YpT f=true ->f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->List.In f Qf2.closed \/List.In f Yfb8.
Proof.
intros P B R S;apply existsb_exists in P as(k&I&E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k&J&E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End QbGJ.
Module QbGK.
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
Import Qbs QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QbEU QCy Qcf Qvk QQ QEW Qko QAy Qf2.
Open Scope N_scope.
  Definition mid2(f:funname):bool:=YfUD f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").
Definition YfbA:=filter(fun it=>negb(mid2(fst it)))YfU8.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))YfbA))end.
Local Example u256_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfbB args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
Proof.
assert(B1:bool_decide(strlit "u256_to_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "u256_to_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "u256_to_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
assert(B4:bool_decide(strlit "u256_to_be32"=strlit "st_be32")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,B4,(proj2(bool_decide_spec _)eq_refl);destruct args as[|a[|d[|x l]]];try discriminate.
intros[= <-];exists a,d;auto.
Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section B2.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed2.
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YLT rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).
End B2.
  End QbGK.
Module QbGL.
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
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QbEU QZj Qvk QrX QEW Qko Qav QAy Qf2 Qym QbGE.
Open Scope N_scope.
  Definition handled3(f:funname):bool:=YfUD f||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition YfbC(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f&&negb(handled3 f) |_=>false end.
Definition YfbD:=filter(fun it=>negb(handled3(fst it)))YfU8.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))YfbD))end.
Definition YfbE:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f&&negb(handled3 f))(map fst(functions guestAst))).
Definition YfbF f:=negb(YfU7 f YfbE).
Definition YfbG:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb YpT closed3=true/\forallb(YaF YfbC YfbF)(functions guestAst)=true/\ forallb(fun r=>excludes_site YfbC YfbF(bodyof r))YfbG=true/\(forall r,In r YfbG ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma YfbH args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma YfbI args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(Yfay(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YLT rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\ w2n st+64<=scratchStart/\w2n pad+128<=scratchStart.
End B3.
  End QbGL.
Module QbGM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QqD QDK QbEU QbEV QZj QEW Qko Q3p Qav QAy.
Open Scope N_scope.
Import QIA QbGG QbGH.
Theorem YfbJ {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:code en=Yi ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->okH scratchStart en0 en ->okLo(w2n c+8)en0 en -> (forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) -> (forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Yj6 de=None) -> (forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YN p f args ->isW f=true ->QJ.entry_call s f args bd ls rt -> (exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->Yft bd(set_locals ls(dec_clock s))c) ->Yft rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfJM isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(YkG _ _ _ _ _ _ _ A))as K.
exact(YeL1 isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c(N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(YeL2 isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c(N.le_refl _)E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En(Yfb6 isW wreq spec inS[]scratchStart(w2n c+8)rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.
Theorem YfbK {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0084.QbEV.u_ok as(Root&Fl&Cl&X&Du).
destruct(Ydv s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(YfbJ isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(YaU sb_mark YfUI Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaU sb_mark YfUI Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;destruct(Yj6 de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs&Wq&Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
destruct(YfUB args' rs Wq)as(d' &v& -> & ->).
destruct(Ydv s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0084.QbEU.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
exact(Yfb4 s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End QbGM.
Module QbGN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbA QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QqD QDK QbEU Qym QZj QQ QEW Qko.
Open Scope N_scope.
Import QbGC QbGE QbGF QbGL QbGK QbFy QbGM QbGG Qys QJy QbFz QCq QCB Qan.
Theorem YfbL {F}(s:state 64 F)f args' bd ls' rt' c:mapped s ->YLm s YQ6 YTu ->w2n YG<=w2n c ->QJ.entry_call s f args' bd ls' rt' ->handled3 f=true ->YfU5 f=false ->forall rs,wreq3 f args'=Some rs -> (forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a/\w2n a+n<=scratchStart) ->Ypf c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold Ylz;auto. }
assert(Whole:Yft bd(set_locals ls'(dec_clock s))c ->Ypf c s bd ls').
{ intros Writes r t Run _;exact(YhE bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _) (checked_callee _ _ _ _ _ _ Cs En)r t Run). }
pose proof H3 as Hf';unfold handled3,YfUD in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
*apply bool_decide_spec in Bz;subst f;rewrite Yfax in Wq;apply Whole;exact(Yfb3 s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bc;subst f;rewrite Yfaw in Wq;apply Whole;exact(Yfb0 s args' bd ls' rt' rs c Cs En Wq Sep).
*apply bool_decide_spec in Bs;subst f.
rewrite(Yfay(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfUB args' rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0084.QbEU.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfb4 s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bs;subst f.
rewrite(Yfay(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(YfUC args' rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0084.QbEU.sb32_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(Yfb5 s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
*apply bool_decide_spec in Bh;subst f.
destruct(YfbH args' rs Wq)as(a&b&d& -> & ->).
destruct(Ydv s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o&_&Eo&_).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo&Hi).
exact(YfaD s a b d bd ls' rt' o c M G En Eo ltac:(lia)Front Lo).
*apply bool_decide_spec in Bu;subst f;rewrite YfbI in Wq.
destruct(YfbB args' rs Wq)as(a0&d& -> & ->).
destruct(Ydv s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En QbGK.u256_decl eq_refl eq_refl)as(w&_&Ew&_).
apply Whole;exact(YfbK s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End QbGN.
Module QbGO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaq Qac Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw Qag CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QDK QbEU Qym QZj QQ QrX QEW QFT Qko Qav Qf2.
Open Scope N_scope.
Import QIA QbGL QbGH Qys QJy QCq QCB Qan QbGN.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:keeps_key(strlit "sha_st")Ycdj(bodyof kr)=true/\ keeps_key(strlit "sha_pad")Ycdj(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfbM {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F)args ls rt ev c:chk isW3 wreq3 contracts inside[] [] [] [] (bodyof kr)=true -> (forall f,inside f=true ->fcheck isW3 wreq3 contracts inside[]f=true) ->mapped caller ->YLm caller YQ6 YTu ->w2n YG<=w2n c ->QJ.entry_call caller kr args(bodyof kr)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ypf c caller(bodyof kr)ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YpT kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo(w2n c+8) []u)by(intros q u _ g k p[]).
assert(Rl:okLo(w2n c+8) []en)by(intros g k p[]).
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeQf isW3(bodyof kr)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeQj _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yj6 de)as[k|]eqn:K end.
*exact(YeQl caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
*exact(YeL1 isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst v A K D V c(N.le_refl _)).
+intros dst D;exact(YeL2 isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 _ _ s dst A D c(N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YkG _ _ _ _ _ _ _ A)as R.
pose proof(YJ _ _ Ce _ _ R)as Cs.
destruct(YfU5 f)eqn:Ez.
{ assert(Writes:Yft bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfU6 s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeQu s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YhE bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct QbGL.b3m_ok as(_&Cl&Xs&_).
pose proof(proj1(forallb_forall _ _)Xs kr(or_intror(or_introl eq_refl)))as X.
pose proof(YaU YfbC YfbF Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfbC]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(Yfb6 isW3 wreq3 contracts inside[]scratchStart(w2n c+8) (bodyof kr)en[] []Ce Hd(N.le_refl _)HAall Root(okG0 kr scratchStart en)GL(okH0 scratchStart en)Rl(sok0 en)Fall b0 e0 p s f actual A Here Wf)as(rs&Wq&Rg).
refine(YfbL s f actual bd als art c(path_mapped _ en _ _ M R)_ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S&P&_).
unfold YLm;rewrite(proj2(Yai _ _ S _ _ _ _ Ce(proj1 sha_kept)R)), (proj2(Yai _ _ P _ _ _ _ Ce(proj2 sha_kept)R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGO.
Module QbGP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK Qym QZj QEW Qko Qf2.
Open Scope N_scope.
Definition YfbN:=strlit "pre_kzg_point_evaluation".
Definition YfbO:=Eval vm_compute in rootS3 YfbN.
Definition YfbP:=Eval vm_compute in iter3 16 YfbO[].
Definition YfbQ:=tlook YfbP.
Definition kzg_in f:=memb f(YfbO).
Example kzg_check:chk isW3 wreq3 YfbQ kzg_in[] [] [] [] (bodyof YfbN)=true/\ forallb(fcheck isW3 wreq3 YfbQ kzg_in[])(YfbO)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfbR f:kzg_in f=true ->fcheck isW3 wreq3 YfbQ kzg_in[]f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
End QbGP.
Module QbGQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK Qym QZj QEW Qko Qf2.
Open Scope N_scope.
Import QGS Q8p.
Definition YfbS:=List.map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition YfbT:=Eval vm_compute in flat_map rootS3 YfbS.
Definition YfbU:=Eval vm_compute in iter3 16 YfbT[].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook YfbU f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(bn_req f,[])].
Definition bn_in f:=memb f YfbT.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in[] [] [] [] [] (bodyof r))YfbS=true/\ forallb(fcheckA isW3 wreq3 bn_contract bn_in[])YfbT=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfbV f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in[]f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
End QbGQ.
Module QbGR.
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
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 Qey QcV Qr0 Qrw QId Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX QD6.
Local Opaque Yi guestAst evaluate.
  Import QGS QbGD QbGC.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma YfbW rl {F} H env ie(s:state 64 F)e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->Ylz cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(Yfak cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yfak cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(Yfak cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(Ydi2 e g E0 k Gp)as ->.
destruct(YJH _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(YdhB _ _ _ Ag)Ea)as Rm;unfold Ylz in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydhn ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YZc by exact Mk';lia);rewrite YZc by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(Yfak cell H env s _ n a Hd O P E)].
pose proof(Ydi1 e b E0 k Ip)as ->.
destruct(YdhE _ _ _ P)as(r&Ir&Le).
destruct(YJH _ _ _ _ E)as(pa&mb&Ea&Mb&Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold Ylz in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(Ydhn ie rl s Oi R E0 lo h ve Ae Ee)as(xe& -> &Bx);cbn in Mb;injection Mb as<-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite YZc by exact Mk';lia);rewrite YZc by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F)q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+exact(sep_decI_ok cell isW wreq(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhf;exact(Ys1 x k K).
+exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+exact(YFP se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post[]p ie);split;[exact A|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(Ydhz[](p,s)ie None u eq_refl Ii(YtF s)H0(or_introl eq_refl)).
+exact(sok_SP se s u So(YGn(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeP3 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok[]g ie s w Ii(YtF s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeP3 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,ix,(refT[]g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YtF s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s _ O);intros k K;reflexivity.
+exact(YdhP g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YtF s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(Ydhv _ 7 J Cl),!YdNl;exact A|split;[|split;[|split]]]; [apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |refine(Ydhs _ _ u Cl(Ydhz[](p,dec_clock s)(refT[]g J)r u eq_refl _(YtF _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YtF s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(YdhR se s _ key So);intros x N;rewrite Yhf by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFP se _ key sh val So' Hs)end. }
3:{ apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeP2 ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfao cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-;unfold Ylz in*;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true/\sepH cell H env' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' &env' &ix' &ie' &A' &O' &Oi' &Ii' &S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->Yj6 de=None ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(YdhK se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Yfap cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfbW[]H env ie s de(8*n)dst Hd O Og Ii(YtF s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Yfap cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfbW[]H env ie s de 1 dst Hd O Og Ii(YtF s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->exists rs,wreq f(map(csub ie)args)=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(Yfap cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F)f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->fcheckA isW wreq alts inS stat f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\ iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs&Av&L&_)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQ2 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhb;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhe _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhc ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhd _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQ2 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQ2 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhe _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true/\sepH cell H env u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0[] []q u Root Ro(okIx_nil _)(YeOy _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(YkG isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfap cell isW wreq(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YeP4 ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold YeOv in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie[]x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(Ydhn ie[]s Iip(YtF s)x l h v Ae Ev)as(w& -> &Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs&Av&_);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(YJ _ _ C _ _(YkG isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab&Ob&Sb&Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ _ _[]_ q u Ab Ob(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkG isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkG isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yj6 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))D).
Qed.
  Theorem sep_actA_wcall b0 e0 q(s:state 64 F)f args:act isW rb start b0 e0 q s ->YN q f args ->isW f=true ->exists ie rs,iok ie s/\wreq f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz cell H a n) /\ forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se&env&ix&ie&Ap&Op&Oip&Iip&Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A)))as(rs&Rq&Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(YeP4 ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End QbGR.
Module QbGS.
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
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QbEU QZj Qvk QrX QEW Qko Qav QAy Qf2 Q8p QGS.
Open Scope N_scope.
  Definition handled5(f:funname):bool:=YfUD f||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition YfbX(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handled5 f) |_=>false end.
Definition YfbY:=filter(fun it=>negb(handled5(fst it)))YfU8.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))YfbY))end.
Definition YfbZ:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f&&negb(handled5 f))(map fst(functions guestAst))).
Definition Yfba f:=negb(YfU7 f YfbZ).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT[] [] [] [] (bodyof r))closed5m=true/\ forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true/\ forallb(fun r=>root_keeps(bodyof r) &&YpT r&&excludes_site YfbX Yfba(bodyof r))closed5m=true/\ forallb(YaF YfbX Yfba)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->YfU5 f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfUD in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma Yfbb {F}(s:state 64 F)g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F)g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->QJ.entry_call s f args bd ls rt ->QJ.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs&Av&L&Ck);exists vs;split;[exact(Yfbb s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGS.
Module QbGT.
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
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QbEU QZj QEW Qko Q3p QAy.
Open Scope N_scope.
Import QbGC Q6v Qacx QJy Qcf QbEa.
Import asm.
Theorem Yfbc {F}(en:state 64 F)(o sz c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->w2n sz+32<dimword 64 ->Ylz c scratchStart o(w2n sz) ->Yft(Yh guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit(Room&Gap);rewrite brB_eq.
pose proof ProofBatch0084.QbEU.scratch_room2 as Cl.
apply(YfJM brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qcf.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;cbv[brB brI1 brI2 brA1 brMc brMz Qcf.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
pose proof(YfUR(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(YfUR(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:YfUP p=true)by(destruct p;cbn[YN]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av&La&Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qcf.subs app]in I.
repeat(destruct I as[<-|I];[cbn[YN]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+destruct(ProofBatch0084.QbEU.helper_decls)as(_&_&Dc).
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;rewrite La in El;injection El as<-.
refine(YdMo _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+destruct(ProofBatch0084.QbEU.helper_decls)as(_&Dz&_).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
rewrite Ea in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
rewrite Es in El;injection El as<-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(YdAT _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
  Theorem Yfbd {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->Ylz c scratchStart o(w2n sz) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(Ydv s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
destruct(Ydv s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q&_&Eq&Hq).
rewrite En' in Eq;injection Eq as<-.
pose proof ProofBatch0084.QbEU.scratch_room2 as R2.
exact(Yfbc(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hq ltac:(destruct Room;lia)Room).
Qed.
Lemma Yfbe {F}(s:state 64 F)args bd ls rt rs c:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args bd ls rt ->wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(YfUT args rs W)as(b&l&st&n&d&w& -> &Cv& ->).
destruct(Ydv s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o&_&Eo&_).
exact(Yfbd s _ bd ls rt c C En n d o w eq_refl eq_refl(YdhC s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End QbGT.
Module QbGU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QDK QbEU QZj QEW Qko Q3p Qayb Qav Qf2.
Open Scope N_scope.
Import QbGC QIA QJy QGS QbGR.
Definition serial_names:=List.map strlit["st_be64";"st_be32";"bswap64"].
Definition Yfbf f:=memb f serial_names.
Definition Yfbg f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition Yfbh f x n:=chkA sbW sbreq Yfbg Yfbf[] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&excludes_site sb_mark Yfbf(bodyof(strlit f)).
Example serial_ok:forallb(fcheckA sbW sbreq Yfbg Yfbf[])serial_names=true/\ forallb(YaF sb_mark Yfbf)(functions guestAst)=true/\ Yfbh "st_be64" "p" 8=true/\Yfbh "st_be32" "p" 4=true/\ Yfbh "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfbi {F}(en:state 64 F) (rb:prog 64)x n p c:code en=Yi ->chkA sbW sbreq Yfbg Yfbf[] [] [(strlit x,n)] [] []rb=true ->excludes_site sb_mark Yfbf rb=true ->Ya en(strlit x)p ->Ylz c scratchStart p n ->Yft rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(YaU sb_mark Yfbf Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[(strlit x,n)]en).
{ intros y k v[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Fall:forall g,Yfbf g=true ->fcheckA sbW sbreq Yfbg Yfbf[]g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(Yso _ _ I)). }
apply(YfJM sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exfalso;pose proof(YaU sb_mark Yfbf Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+destruct(sep_actA_store c sbW sbreq Yfbg Yfbf[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq Yfbg Yfbf[]scratchStart _ en[] [(strlit x,n)]Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_& [Under|Over]);[subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End QbGU.
Module QbGV.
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
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QqD QDK QbEU Qym QZj QEW QFT Qko Q3p Qayb Qav QAy Qf2.
Open Scope N_scope.
Import QbGC QIA QbGF QbGK QbGG QJy QGS QbGR QbGS QbGT QbGU QbGQ Q8p.
Lemma Yfbj f a:handled5 f=true ->YfU5 f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,YfUD in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem Yfbk {F}(caller:state 64 F)r args ls rt ev c:In r YfbS ->code caller=Yi ->QJ.entry_call caller r args(bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yft(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct QbGS.b5m_ok as(_&_&Rk&Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check)r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp&X);apply andb_true_iff in Kp as(Keep&Port).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbGU.serial_ok as(_&_&S64&S32&U256).
apply(YfJM isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(Yj6 de)as[k|]eqn:K.
+exact(YeQl caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
+pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfbV b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfbV b0 e0 de dv s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in[]scratchStart(bodyof r)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfbV b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(YfU5 f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(YkG _ _ _ _ _ _ _ A))as Evs.
exact(YfU6 s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeQu s f args' bd ls' rt' Cs Hh En c).
+destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(YaU YfbX Yfba Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YfbX]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(Yfbj f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof Hf as Hf';unfold handled5,YfUD in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(Yfb3 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Yfb0 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUB a2 rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbEU.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUC a2 rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbEU.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(Yfbe s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(YfbB a2 rs Wq)as(a0&d& -> & ->).
destruct(Ydv s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbGK.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End QbGV.
Module QbGW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QZj QD6 QEW Qko QAy Qf2.
Open Scope N_scope.
Import QJy Qcf.
Definition YZ8:=strlit "pre_p256verify".
Definition Yfbl f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition Yfbm(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfU5 f then Some[]else if bool_decide(f=strlit "memzero")then wreq1 f args else None.
Definition Yfbn:renv:=[(strlit "u256_ws",640)].
Definition Yfbo:=Eval vm_compute in filter(fun f=>negb(Yfbl f))(rootS YZ8).
Definition Yfbp:=Eval vm_compute in iter 16(rootS YZ8) [].
Definition Yfbq:=tlook Yfbp.
Definition Yfbr f:=memb f Yfbo.
Definition Yfbs(_:funname):list(nat*(N*N)):=[].
Example p256_checks:chkI Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs[] [] [] [] (Qf2.bodyof YZ8)=true/\ forallb(fcheckI Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs)Yfbo=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfbt f:Yfbr f=true ->fcheckI Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
End QbGW.
Module QbGX.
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
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 QfO QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK QZj QQ QEW Qko Qf2.
Open Scope N_scope.
Import Qys QJy QbL QCy QOt QyK QOj QgY.
Local Opaque Yi guestAst evaluate.
Local Example digit_facts:sget(Qko.params(strlit "digits_divmod")) (strlit "u")=Some One/\ YeY(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfbu {F} root(start s:state 64 F)args bd ls rt ws c:In root closed2 ->mapped s ->QJ.entry_call s(strlit "digits_divmod")args bd ls rt ->reached(Qf2.bodyof root)start bd(set_locals ls(dec_clock s)) ->code start=Yi ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->Ypf c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[Yah]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(Yj1(bd,set_locals ls(dec_clock s))Cs(Ysy _ _ _ _ _ _ Cs En(proj2 digit_facts))_ _ Run payload eq_refl). }
destruct QOj.YeOo as(ps&Lk).
pose proof(QgY.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(QyK.Ydxu root start _ Ir C At)as(k&Ks&Hm&Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(QyK.entry_sok _ _ _ _ _ _ Cs En _ _(proj1 digit_facts))as(vu&U&Sh);destruct(YfD vu Sh)as(up& ->).
exact(Ydxe(set_locals ls(dec_clock s))last ws k up c ret M U Ws Hm K16 Nz ltac:(pose proof(w2n_lt c);lia)ltac:(lia)Run).
Qed.
End QbGX.
Module QbGY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qac Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw Qag CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QDK QbEU QZj Qvk QQ QrX QEW QFT Qko Qayb Qf2.
Open Scope N_scope.
Import QbGC QbGD QIA QbGG Qys QJy QbGW QbGX QCy.
Local Opaque Yi guestAst evaluate.
Local Lemma Yfbv:In YZ8 closed2.
Proof. right;left;reflexivity. Qed.
Theorem Yfbw {F}(caller:state 64 F)args ls rt ev c ws:mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller YZ8 args(bodyof YZ8)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof YZ8)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ypf c caller(bodyof YZ8)ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YpT YZ8=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YZ8)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydxh YZ8 Yfbv)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yai _ _(YHI _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YZ8)en p s ->sepG c scratchStart Yfbn s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold Ylz;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeQf Yfbl(bodyof YZ8)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeQj _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yj6 de)as[k|]eqn:K end.
*exact(YeQl caller s YZ8 args(bodyof YZ8)ls rt _ _ k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs scratchStart(bodyof YZ8)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfbt b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
+intros dst D;destruct(sep_actI_byte c Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs scratchStart(bodyof YZ8)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfbt b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YkG _ _ _ _ _ _ _ A)as R.
pose proof(YJ _ _ Ce _ _ R)as Cs.
destruct(YfU5 f)eqn:Ez.
{ assert(Writes:Yft bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller YZ8 args(bodyof YZ8)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfU6 s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeQu s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YhE bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yfbu YZ8 en s actual bd als art ws c Yfbv(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c Yfbl Yfbm Yfbq Yfbr Yfbn Yfbs scratchStart(bodyof YZ8)en[] []Ce Hd(N.le_refl _)HAall(proj1 p256_checks)HG Ro(sok0 en)Yfbt b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold Yfbm in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(Yfb3 s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(YhE bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGY.
Module QbGZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QZj QD6 QEW Qko QAy Qf2.
Open Scope N_scope.
Import QJy Qcf.
Definition YYS:=strlit "pre_ecrecover".
Definition Yfbx f:=isW1 f||bool_decide(f=strlit "digits_divmod").
Definition Yfby(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=if bool_decide(f=strlit "digits_divmod") ||YfU5 f then Some[]else if bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "keccak256")then wreq1 f args else None.
Definition Yfbz:renv:=[(strlit "u256_ws",640)].
Definition Yfc0:=Eval vm_compute in filter(fun f=>negb(Yfbx f))(rootS YYS).
Definition Yfc1:=Eval vm_compute in iter 16(rootS YYS) [].
Definition Yfc2:=tlook Yfc1.
Definition Yfc3 f:=memb f Yfc0.
Definition Yfc4(_:funname):list(nat*(N*N)):=[].
Example recovery_checks:chkI Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4[] [] [] [] (Qf2.bodyof YYS)=true/\ forallb(fcheckI Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4)Yfc0=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfc5 f:Yfc3 f=true ->fcheckI Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4 f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
End QbGZ.
Module QbGa.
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
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QbET QDK QZj QEW Qko QAy.
Open Scope N_scope.
  Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))YfU8))end.
Lemma Yfc6 args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque Yi guestAst evaluate dispatcher.
End QbGa.
Module QbGb.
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
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 QfO QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC Qgc QeZ QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QbEU QZj QEW Qko QAy.
Open Scope N_scope.
Import QbGC Qys QJy Qan Qcr QbBW QCX Qgc QeZ QbGa.
Local Opaque evaluate Yi guestAst.
Theorem Yfc7 {F}(s:state 64 F)args bd ls rt c rs:code s=Yi ->Yb6 s Yc1 Yc0 YG ->w2n YG<=w2n c ->QJ.entry_call s(strlit "keccak256")args bd ls rt ->wreq1(strlit "keccak256")args=Some rs -> (forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->Ylz c scratchStart a n) ->Ypf c s bd ls.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(Yj1(bd,set_locals ls(dec_clock s))C(Ysy _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity))_ _ Run payload eq_refl). }
destruct(Yfc6 args rs Req)as(src&len&dst& -> & ->).
destruct(Ydv s _[src;len;dst]bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter ProofBatch0082.QbBW.observed_keccak_decl eq_refl eq_refl)as(out& -> &Eout&Out).
destruct(Ydv s _[src;len;dst]_ ls rt _ _ _ 1%nat(strlit "n")len C Enter ProofBatch0082.QbBW.observed_keccak_decl eq_refl eq_refl)as(n&_&_&Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit&Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0084.QbEU.scratch_room2 as Hd.
refine(YbnG(set_locals ls(dec_clock s))t Yc1 Yc0 out(w2n n)ret C St Pad Out _(w2n_lt n)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run(Yja c(memory s c))_ _).
- rewrite n2w_w2n;exact Len.
- unfold Yy6,YiA,YnO;cbn[Yja cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbGb.
Module QbGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qac Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw Qag CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QqD QDK QbEU QZj Qvk QQ QrX QEW QFT Qko Qayb Qf2.
Open Scope N_scope.
Import QbGC QbGD QIA QbGF QbGK QbGG Qys QJy Qan QbGZ QbGb Qcr QlY QbBW QbGU QbGT QbGX QCy.
Local Opaque Yi guestAst evaluate.
Local Lemma recovery_member:In YYS closed2.
Proof. left;reflexivity. Qed.
Theorem Yfc8 {F}(caller:state 64 F)args ls rt ev c ws:Yb6 caller Yc1 Yc0 YG ->w2n YG<=w2n c ->mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->w2n c<=scratchStart ->QJ.entry_call caller YYS args(bodyof YYS)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof YYS)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Ypf c caller(bodyof YYS)ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:YpT YYS=true)by(vm_compute;reflexivity).
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof YYS)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(Ydxh YYS recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(Yai _ _(YHI _ _ I)_ _ _ _ Ce(K _ I)R));exact Ws. }
assert(HG:forall p s,reached(bodyof YYS)en p s ->sepG c scratchStart Yfbz s).
{ intros p s R g k v[E|[]]V;injection E as<- <-;rewrite(Keep _ _ R)in V;injection V as<-;unfold Ylz;lia. }
assert(Ro:sepH c scratchStart[]en)by(intros g k p[]).
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(YeQf Yfbx(bodyof YYS)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeQj _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yj6 de)as[k|]eqn:K end.
*exact(YeQl caller s YYS args(bodyof YYS)ls rt _ _ k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actI_store c Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4 scratchStart(bodyof YYS)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfc5 b0 e0 _ _ s dst v A K D V)as(FitD& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
+intros dst D;destruct(sep_actI_byte c Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4 scratchStart(bodyof YYS)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfc5 b0 e0 _ _ s dst A D)as(_& [Under|Over]);[intro E;subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(YkG _ _ _ _ _ _ _ A)as R.
pose proof(YJ _ _ Ce _ _ R)as Cs.
destruct(YfU5 f)eqn:Ez.
{ assert(Writes:Yft bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller YYS args(bodyof YYS)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(YfU6 s actual bd als art ev c Cs Evs En Fr Out).
- exact(YeQu s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(YhE bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(Yfbu YYS en s actual bd als art ws c recovery_member(path_mapped _ en _ _ M R)En _ Ce(Keep _ _ R)Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c Yfbx Yfby Yfc2 Yfc3 Yfbz Yfc4 scratchStart(bodyof YYS)en[] []Ce Hd(N.le_refl _)HAall(proj1 recovery_checks)HG Ro(sok0 en)Yfc5 b0 e0 p s f actual A Here Wf)as(rs&Req&Range).
unfold Yfby in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_||_)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(Yfc7 s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0082.QbBW.signature_keccak_keys YYS recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc&Pc).
unfold Yb6;rewrite(proj2(Yai _ _ Sc _ en _ _ Ce Ks R)), (proj2(Yai _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:Yft bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(Yfb3 s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(Yfb0 s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(Yfbe s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(YfbB actual rs Req)as(a0&d& -> & ->).
destruct(Ydv s _[a0;d]bd als art _ _ _ 1%nat(strlit "out")d Cs En QbGK.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
destruct QbGU.serial_ok as(_&_&_&_&U256).
unfold Yfbh in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(Yfbi(set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(YhE bd(set_locals als(dec_clock s))c Cs Writes(bd,set_locals als(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGc.
Module QbGd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QDK Qym QZj QEW Qko Qf2.
Open Scope N_scope.
Import QGS Q8p.
Definition Yfc9:=List.map strlit["pre_alt_bn128_pairing_check"].
Definition YfcA:=Eval vm_compute in flat_map rootSB Yfc9.
Definition YfcB:=Eval vm_compute in iter3 16 YfcA[].
Definition YfcC(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook YfcB f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(YfcC f,[])].
Definition pair_in f:=memb f YfcA.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in[] [] [] [] [] (bodyof r))Yfc9=true/\ forallb(fcheckA isWB wreqB pair_contract pair_in[])YfcA=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfcD f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in[]f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
End QbGd.
Module QbGe.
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
Import Qaf.
Import RunInvCont.
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 QvR SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qa1 Qey Qcs QnA QcV Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QbEU QZj QEW Qko Q3p Q8a Qf2.
Import Q8p QEw LinRel Qcf Qey Qi7 SiteTracker QIC QbEb QbEa Qa1 QcV QfL QnA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfcE {F} k sh f args q(s t:state 64 F)r:evaluate(DecCall k sh f args q,s)=(r,t) -> (r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(clock s=?0)eqn:C;[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r0|]z]eqn:Run;[destruct r0|];try solve[injection E as<- _;destruct Nr as[D|[D|(v9&D)]];discriminate D].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- _;destruct Nr as[D|[D|(v' &D)]];discriminate D].
destruct(evaluate(q,_))as[r' last]eqn:Body;injection E as<- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)])) (DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)] (If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:Yh guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F)r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) -> (r=None/\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/ (r<>None/\r<>Some Continue/\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as<- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as<- _; (split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(YEQ _ _ _ _ Ea)as(v1&Ev1& ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as<-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(YoU _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+exfalso;destruct(YfcE _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val&u0&last&Eq&_).
destruct(YeQJ _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+right;left;destruct(YfcE _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val&u0&last&Eq&_).
destruct(YeQJ _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite Yua by discriminate;exact Lm. }
destruct(Yml _ _ _ _ _ Ei Eb)as(-> &_);reflexivity.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+left;destruct(YfcE _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val&u0&last&Eq& ->).
destruct(YeQJ _ _ _ _ _ _ Eq)as[(w&_&Eb)|(Q&_)];[|discriminate Q].
destruct(negb _).
*exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
*rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as<-.
split;[reflexivity|cbn[set_locals locals];rewrite YcLt;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite Yua by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F)iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F)iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None/\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w&Gv&W0& -> &_)|[(w&Gv&Nz&Cl&r1&u1&B&Rest)|(Nn&Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(YdO3 asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> &Lu)|[->|(N1&N2&N3)]].
- destruct Rest as[(_&E1)|[(Rb&_)|(N1&_)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia)E1).
- destruct Rest as[([Q|Q] &_)|[(Rb&_)|(_&_&_&Rr&_)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] &_)|[(_& -> &_)|(_&_&_&Rr&_)]].
+exfalso;exact(N1 Q).
+exfalso;exact(N2 Q).
+left;reflexivity.
+right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
  Theorem YfcF {F}(en t:state 64 F)nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->evaluate(Yh guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w/\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0&u1&V0&E1&_);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as<-.
destruct(YM5 _ _ _ _ _ E1)as[El|(m&El&Er)].
- destruct(pdW_ret nw _ _ nw _(YoU _ _ _)(N.le_refl _)El)as[Q|[(w&Q&Bw)|(_&N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(Yml _ _ _ _ _ Ev Er)as(-> &_);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
  Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false|_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true/\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfcG {F} g(en:state 64 F)c:code en=Yi ->memb g SF=true ->Yft(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl&Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)by(intros h f Ih If;exact(Yso f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(Yso g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF/\In p(subs(bodyof h))).
{ intros p s R;destruct(YdiB(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h&Ih&Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma YfcH {F}(s:state 64 F)f args bd ls rt c:code s=Yi ->QJ.entry_call s f args bd ls rt ->memb f SF=true ->Yft bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(YfcG f(set_locals ls(dec_clock s))c C M). Qed.
Lemma YfcI {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->exists v z,is_valid_value s Local k v=true/\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as<-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma YfcJ(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(YdG4 a Qa),(YdG4 b Qb),(YdG4 c Qc),(YdG4 d Qd);reflexivity.
Qed.
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
  Definition c4:shape:=Comb[One;One;One;One].
Definition smAddr:exp 64:=Op asm.Add[kv "a";Panop Mul[Op asm.Add[kv "s";kv "i"];panLang.Const(n2w 32)]].
Definition smWB:prog 64:=Dec(strlit "bi")c4(panLang.Load c4(Op asm.Add[kv "b";Panop Mul[kv "i";panLang.Const(n2w 32)]])) (DecCall(strlit "p")c4(strlit "fq_mul")[kv "q";kv "bi"] (Dec(strlit "ai")c4(panLang.Load c4 smAddr) (Seq(panLang.Call(Some(Some(Local,strlit "ai"),None))(strlit "fq_sub")[kv "ai";kv "p"]) (Seq(panLang.Store smAddr(kv "ai"))(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])))))).
Definition smW:prog 64:=While(Cmp asm.NotLower(kv "db")(kv "i"))smWB.
Definition smB:prog 64:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq smW(panLang.Return(panLang.Const(n2w 0)))).
Lemma sm_eq:Yh guestFn_fq_poly_submul=smB.
Proof. reflexivity. Qed.
Definition inbody(q:prog 64):bool:=match q with While _ _|panLang.Return _=>false|Dec x _ _ _=>negb(bool_decide(x=strlit "i")) |Seq(While _ _)_=>false|_=>true end.
Definition inai(q:prog 64):bool:=match q with Seq(panLang.Call _ _ _)_|panLang.Call _ _ _|Seq(panLang.Store _ _)_|panLang.Store _ _|Assign _ _ _=>true|_=>false end.
Definition SMI {F}(dbw:word 64)(q:prog 64)(u:state 64 F):= (inbody q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n iw<=w2n dbw) /\ (inai q=true ->forall v,FLOOKUP(locals u)(strlit "ai")=Some v ->shape_of v=c4).
Lemma SMI_tr {F} dbw p q(s u:state 64 F):implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals s)(strlit "i") ->FLOOKUP(locals u)(strlit "ai")=FLOOKUP(locals s)(strlit "ai") ->SMI dbw p s ->SMI dbw q u.
Proof.
intros B1 B2 Ei Ea(H1&H2);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ei;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ea;exact(H2 B2).
Qed.
Lemma SMI_vac {F} dbw q(u:state 64 F):inbody q=false ->inai q=false ->SMI dbw q u.
Proof. intros B1 B2;split;intro Q;congruence. Qed.
Lemma SMI_wbody {F} dbw q(s:state 64 F)w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a&b&La&Lb);rewrite Ld in La;injection La as<-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(YdO3 asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F)val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1&_);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Yua by discriminate;exact(H1 B1).
- intros _;rewrite YoU;intros v E;injection E as<-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F)f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1&H2);destruct(YfcI _ _ _ _ _ E)as(v&z&Vv& ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Yua by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite YoU;intros v' E';injection E' as<-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F)dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(Yjq(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcf.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0|- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end|match goal with Sx:Comb _=shape_of _|- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>pose proof(YeN(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;pose proof(YeN(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|first[reflexivity|rewrite Yua by discriminate;reflexivity]|first[reflexivity|rewrite Yua by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F)b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKG _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qcf.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem YfcK {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->Yft(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
apply(YfJM isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(Yjq(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(Yjq(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcf.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(YfcJ v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32; [reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdHu;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]); [unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qcf.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
refine(YfcH s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)], (Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YfcL {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(Ydv s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(Ydv s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(Ydv s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(YfcK(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End QbGe.
Module QbGf.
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
Import Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qey Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QbEU QZj QEW Qko Q3p Q8a.
Import Q8p QEw Qcf Qey Qi7 SiteTracker QbEb QbGe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGC.
Theorem YfcM {F}(en:state 64 F)(aw sw dbw c:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->Ylz c scratchStart aw 416 ->Yft(Yh guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12(Ra&Gap);rewrite sm_eq.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
apply(YfJM isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1&H2).
pose proof(Yjq(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(Yjq(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qcf.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(YfcJ v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32; [reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply YdHu;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia]); [unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;cbv[smB smW smWB smAddr c4 kv Qcf.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
refine(YfcH s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP Yi(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)], (Yh guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YfcN {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "fq_poly_submul")args bd ls rt ->forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->w2n sw+w2n dbw<=12 ->Ylz c scratchStart aw 416 ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(Ydv s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p& -> &Ep&Hp).
rewrite Ea in Ep;injection Ep as<-.
destruct(Ydv s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3&_&Ep3&Hp3).
rewrite Es in Ep3;injection Ep3 as<-.
destruct(Ydv s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4&_&Ep4&Hp4).
rewrite Ed in Ep4;injection Ep4 as<-.
exact(YfcM(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=Yi)Hp Hp3 Hp4 B12 Ra).
Qed.
End QbGf.
Module QbGg.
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
Import Qaq.
Import RunInvCont.
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qey Qcs QcV Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QbEU QZj QEW QFT Qko Q3p Q8a Qf2.
Import Q8p QEw Qcf Qey Qi7 SiteTracker QcV QaO QbGe QbEa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbGC QbGf Q6v Qacx.
Section Protected.
Variable c:word 64.
    Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\Ylz c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YfcF _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi -> (if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
  Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
  Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
  Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
  Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\ 1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p -> (forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true -> (kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeN k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Yua by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdO4 asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdO3 asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdO3 asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k -> (exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(Yfao c s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B);unfold Ylz in B.
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|unfold Ylz;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Ydb _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qcf.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKG _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qcf.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\Ylz c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
  Lemma mem_call {F}(s:state 64 F)f args bd ls rt x p k:code s=Yi ->QJ.entry_call s f args bd ls rt -> (f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->Ylz c scratchStart p(w2n k) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold Ylz in Room;pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbEU.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdAT _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YdMo _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->Ylz c scratchStart dw 384 ->QJ.entry_call s f args bd ls rt ->memok f args=true ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0084.QbEU.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->Yft bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)]; [destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_) |destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold Ylz in*;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold Ylz in*;lia)). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(YfcN s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt p:code s=Yi ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En;destruct(HC Cp)as(j&Lj&Bj).
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(YfcN s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem YfcO {F}(en:state 64 F)(dw:word 64):code en=Yi ->FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->Ylz c scratchStart dw 384 ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yft(Yh guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=Yi/\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(Ydb _ _ _ _ Ce R)|split;[rewrite(Yjq(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,Ylz c scratchStart dst(8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold Ylz in B;apply YdHu;lia. }
apply(YfJM isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_&HB&_&HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qcf.subs app]in I1.
apply W;unfold Ylz in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as<- <-]|]);[..|destruct I1].
+cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold Ylz in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold Ylz in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p& -> &Rp);unfold Ylz in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-;cbn in V;injection V as<-;cbn.
rewrite N.mod_small;unfold scratchStart in*;lia.
+cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p&Q&Rp);unfold Ylz in Rp;injection Q as<-.
cbn in V;injection V as<-;cbn;lia.
+destruct(HB eq_refl)as(w0&w1&L0&L1&B1&B01&B0).
cbn[eval]in V;pose proof(YfcJ v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p& -> &Rp);unfold Ylz in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
+destruct(HD eq_refl)as(iw&Li&Bi).
cbn[eval]in V;pose proof(YfcJ v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;cbv[fqB Qcf.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Lds&H);pose proof H as(I&_).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qcf.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[YN]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[exact(YfcH s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity)) |match goal with En:QJ.entry_call _ ?f _ _ _ _|- _=>exact(YeQu s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c)end|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity)) |exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En) |exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YfcP {F}(s:state 64 F)args bd ls rt d dw:code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args bd ls rt ->nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->Ylz c scratchStart dw 384 -> (forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs&Av&_).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd&wa& -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y&Ny&Ey);rewrite Ed in Ey;injection Ey as<-;cbn in Ny;injection Ny as<-.
match goal with|- Yft _ ?en c=>refine(YfcO en _ C _ Rd _ _)end; [cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(Yaa _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.
End Protected.
End QbGg.
Module QbGh.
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
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb Qv3 QpC CoreSites3 Qey Qcs QcV Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy QqD QDK QyT QbEU QZj QEW Qko Qf2.
Import Q8p QEw Qcf Qey Qi7 SiteTracker QcV QaO QbGe QbEa Qv3.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true|_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w/\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p/\w2n p+416<=scratchStart.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&match args with[_;panLang.Const k]=>w2n k=?13|_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x&&inG y|_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with|Assign Local x e=>if vcons x then copyok x e else true|Dec x _ e b=>(if vcons x then copyok x e else true) &&vframed b|DecCall x sh f args b=>(if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 sh)else true) &&vframed b|While _ b=>vframed b|Seq a b|If _ a b=>vframed a&&vframed b|panLang.Call(Some(None,None))_ _=>true|panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x&&degcall f args else true|panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N&N3);apply orb_false_iff in N as(N1&N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F)x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F)x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F)f args vs b ls sh v z:code s=Yi ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df&Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:QJ.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa&wb& -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _<-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY|++list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YfcF _ _ w v Ln E)as(w' & -> &B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;exact I0].
destruct(negb _);[|injection E as<- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false/\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false/\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g&I&E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F)x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx&Gy).
cbn[eval]in E;destruct(I _ _ E)as(R&_);destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F)x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F)x f args vs b ls sh v z:code st=Yi ->(if vcons x then inD x&&degcall f args else true)=true ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx&Dc);destruct(D_disj _ Dx)as(Gx&Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F)x shd f args vs b ls sh v z:code st=Yi -> (if vcons x then(inD x&&degcall f args) ||(inC x&&is_c4 shd)else true)=true ->shape_of v=shd ->extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx&S4);destruct(C_disj _ Cx)as(Gx&Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- <-;first[exact I0|contradiction]].
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce&Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
-   destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(A&B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
-   destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction];destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+injection E as<- <-;exact I0.
-   cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx&Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as<- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as<- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as<- <-;contradiction];assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1&_);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as<- <-.
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
  Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true<->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_&L)|(Q&_)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q&_)|(Q&_)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
  Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' &Q& [B|M])L;injection Q as<-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia)B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
  Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' &Q& [B|M])B1 L;injection Q as<-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
  Definition fqB:prog 64:=Eval cbv[Yh guestFn_fq12_inv]in Yh guestFn_fq12_inv.
Lemma fqB_eq:Yh guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x|_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x|[]=>false end.
Definition fcls(q:prog 64):nat:=match q with|DecCall x _ _ _ _=>if bool_decide(x=strlit "d0")then 1 else if bool_decide(x=strlit "linv")then 1 else if bool_decide(x=strlit "cf")then 2 else if bool_decide(x=strlit "qz")then 3 else if bool_decide(x=strlit "ri")then 4 else 0|Dec x _ _ _=>if bool_decide(x=strlit "lead")then 1 else if bool_decide(x=strlit "top")then 2 else if bool_decide(x=strlit "qj")then 3 else if bool_decide(x=strlit "si")then 4 else 0|Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0|panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else if callhead f args "fq_poly_submul" "tmp" then 3 else 0|Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1|Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0|Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz")then 3 else 0|_=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\ 1<=w2n w1/\w2n w1<=w2n w0/\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u/\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[]end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p -> (forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_&HA&HB&HC&HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0&w1&L0&L1&B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w&L&B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&kk))=true -> (kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq&Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F)r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(YeN k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=Yi ->evaluate(a,s)=(None,u) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F)r:vframed b=true ->code s=Yi ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) -> ((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F)x v:good x v ->((fcls q=?0)%nat||((fcls q=?fcls p)%nat&&negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite Yua by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F)x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as<-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(YdO4 asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F)w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I&HA&_).
destruct(HA Cp)as(w1&L1&B1).
destruct(cmp_words _ _ _ _ _ G)as(w0&w1' &L0&L1');rewrite L1 in L1';injection L1' as<-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(YdO3 asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F)x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(YdO3 asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F)w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v&L&B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F)x sh f args q body ls rt val u0:code s=Yi ->vframed(DecCall x sh f args q)=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs&Av&L&Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V&_).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F)x k body ls rt val u0:inG x=true ->code s=Yi ->QJ.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k -> (exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(YdMu s u0 _ body ls rt k val C En eq_refl HA E)as(p& -> &B).
destruct(GD_disj _ Gx)as(Dx&Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F)q u:code en=Yi ->VInv en -> (forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(Ydb _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qcf.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[match goal with Hx:eval _ ?e=Some ?v|- NI _(set_var ?x ?v _)=>refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end|match goal with En:QJ.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val= ?sh|- NI ?qq(set_var ?x ?val(set_locals _ _))=>first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]]end|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity]end|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue|- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0|- NI _(dec_clock _)=>first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity]end|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F)b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YKG _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qcf.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F)x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p/\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
  Lemma mem_call {F}(s:state 64 F)f args bd ls rt c x p k:code s=Yi ->QJ.entry_call s f args bd ls rt -> (f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0.
destruct(ProofBatch0084.QbEU.helper_decls)as(_&Dz&Dc).
destruct Cs as[(-> & ->)|(sr& -> & ->)].
- destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(YcOO _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as<-.
destruct(Ydv s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
refine(Ybet _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x&& (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") &&roomok x k| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") &&roomok x k|_=>false end.
Lemma mem_site {F}(s:state 64 F)f args bd ls rt c dw:code s=Yi ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->w2n dw+384<=scratchStart ->QJ.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0084.QbEU.helper_decls)as(_&Dz&Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->Yft bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr& -> & ->)]; [destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base&_&Eb&_) |destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base&_&Eb&_)];cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p&Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx&Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' &Q&Rp);injection Q as<-.
exact(mem_call s f args bd ls rt c x p k C En Cs Lx ltac:(lia)Hc).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as<-.
exact(mem_call s f args bd ls rt c _ dw k C En Cs Ld ltac:(lia)Hc). }
unfold memok in M;repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;apply andb_true_iff in M as(Fz&Rk);apply bool_decide_spec in Fz;first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=2%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&HB&_)Cp En Hc;destruct(HB Cp)as(w0&w1&L0&L1&B1&B01&B0).
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(YfcL s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F)bd ls rt c p:code s=Yi ->NI p s ->fcls p=3%nat ->QJ.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->Yft bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I&_&_&HC&_)Cp En Hc;destruct(HC Cp)as(j&Lj&Bj).
destruct(Ydv s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar&_&Ea&_).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' &Q&Rp);injection Q as<-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(YfcL s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Example fq_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
  End QbGh.
Module QbGi.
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
Import SiteEm QiP Qav Qd2 PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QDK QZj QrX QEW Qko Qav QAy Qf2 Q8p QGS QbGS QcF.
Open Scope N_scope.
  Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>isWB f&&negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))YfU8.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(YfU7(fst it)bad) &&existsb(fun g=>YfU7 g bad)(snd it))hc_tableP))end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f&&negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(YfU7 f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(YaF hardP_call hardP_allowed)(functions guestAst)=true/\excludes_site hardP_call hardP_allowed(bodyof pR)=true/\ In pR closed5/\YpT pR=true/\ chkA isW1 wreq1 nalts(fun g=>memb g[])statB[] [] [] [] (bodyof bnI)=true/\ forallb(fun f=>isW1 f)(Qcf.callees(bodyof bnI))=true/\ forallb(fun p=>match p with panLang.Store de _=>match Yj6 de with Some _=>false|None=>true end|_=>true end)(Qcf.subs(bodyof bnI))=true/\ wreqB(strlit "fq12_inv")=fun args=>match args with[d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Local Opaque Yi guestAst evaluate dispatcher.
Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=Yi.
Hypothesis Entry:QJ.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:YLT rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.
End Pairing.
End QbGi.
Module QbGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal QY.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 QbA Qcs Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDy Qp8 QbET QqD QDK QbEU QZj QEW QFT Qko Qayb Qav Qf2.
Open Scope N_scope.
Import QbGC QIA QbGF QbGK QbGG Qys QJy QGS QbGR QbGS QbGT QbGU Q8p QbGd QbGg QbGi QbBY QbBa Qcf.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YfcQ {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller pR args(bodyof pR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) -> (forall q u,reached(bodyof pR)en q u ->YfEZ u) ->Ypf c caller(bodyof pR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct QbGi.pm_ok as(Cl&X&_&Port&_&_&_&Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check)pR(or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0084.QbEU.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart[]u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart[]en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
destruct QbGU.serial_ok as(_&_&S64&S32&U256).
refine(YeQf isWB(bodyof pR)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeQj _ _ _ _ _ _ C Port Entry)_ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yj6 de)as[k|]eqn:K end.
*exact(YeQl caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
*pose proof(sep_actA_store c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfcD b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit& [Under|Over]);[apply YZ3;exact Under|apply YeKy;lia].
+intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfcD b0 e0 _ _ s dst A D)as Le.
destruct Le as(_& [Under|Over]);[subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(YJ _ _ Ce _ _(YkG _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in[]scratchStart(bodyof pR)en[] []Ce Hd(N.le_refl _)HAall Root HG Ro Rs YfcD b0 e0 p s f args' A Here Wf)as(ie&rs&Ii&Wq&Rg&Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(YaU hardP_call hardP_allowed Cl _ _ _ _ Ce X(YkG _ _ _ _ _ _ _ A))as M.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qcf.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(YfF0(set_locals ls'(dec_clock s)) (Warm _ _(YkG _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))),empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as<- <-;reflexivity. }
all:assert(Whole:Yft bd(set_locals ls'(dec_clock s))c ->Ypf c s bd ls')by(intros Writes rr t Eval _;exact(YhE bd(set_locals ls'(dec_clock s))c Cs Writes(bd,set_locals ls'(dec_clock s)) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En)rr t Eval)).
all:apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as<-.
destruct(Ydv s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity)eq_refl eq_refl)as(dw&_&Ed&_).
refine(YfcP c s _ bd ls' rt' d dw Cs En eq_refl Ed(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(YkG _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(YfU5 f)eqn:Ez.
+apply orb_true_iff in Ez as[Cg|Hh].
*apply bool_decide_spec in Cg;subst f.
pose proof(YDE caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(YkG _ _ _ _ _ _ _ A))as Evs.
exact(YfU6 s args' bd ls' rt' ev c Cs Evs En Fr Out).
*exact(YeQu s f args' bd ls' rt' Cs Hh En c).
+rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in*;clearbody a2.
pose proof H5 as Hf';unfold handled5,YfUD in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(Yfb3 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(Yfb0 s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUB a2 rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0084.QbEU.helper_decls)eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in S64;apply andb_true_iff in S64 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw(Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(YfUC a2 rs Wq)as(d&v& -> & ->).
destruct(Ydv s _[d;v]bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0084.QbEU.sb32_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in S32;apply andb_true_iff in S32 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw(Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(Yfbe s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(YfbB a2 rs Wq)as(a0&d& -> & ->).
destruct(Ydv s _[a0;d]bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 QbGK.u256_decl eq_refl eq_refl)as(w& -> &Ew&Hw).
unfold Yfbh in U256;apply andb_true_iff in U256 as(Rt&Xs).
exact(Yfbi(set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw(Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGj.
Module QbGk.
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
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qey Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX LinDom Qi7 Qey.
Local Opaque Yi guestAst evaluate.
Import LinRel QbGC.
Section SeparatedLinearRooms.
Variable cell:word 64.
  Definition Y82(H:N)(p:word 64)(n:Z):Prop:= (Z.of_N(w2n p)+n<=Z.of_N H/\ (Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma YfcR H p n:Y82 H p(Z.of_N n) <->Ylz cell H p n.
Proof. unfold Y82,Ylz;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Y82 H px v.
Lemma YfcS {F} H env rm(s:state 64 F)x L px:sepH cell H env s ->sepRm H rm s ->In L(YePg env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->exists v,leval s L=Some v/\Y82 H px v.
Proof.
intros O Om I Lx;unfold YePg in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- &I);apply filter_In in I as(I&B);apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite YePL;split;[reflexivity|];apply YfcR;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F)de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y2x R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->eval s de=Some(ValWord d) ->Y82 H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&En).
destruct(YePi s de x o d Pd E)as(px&ov&Lx' &Eo& ->).
destruct(YfcS H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YePW ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YePK ie R s _ _ Ii Rk En(YePB s _ _ _ _(YZX s _ _ _ _ Ub Ex)(YePL s n)))as W.
destruct(YePj px ov H vx b n Hd(proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad&_);unfold Y82 in*;rewrite Ad;lia.
Qed.
Lemma YfcT {F} H(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y2x R s ->eval s e=Some val ->sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0&I0&I);destruct(negb(memv y L0) &&ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as<- <-;apply andb_true_iff in C as(M0&En);apply negb_true_iff in M0.
rewrite YoU in Lx;injection Lx as ->.
destruct(YePi s e x0 o px Pd E)as(p0&ov&Lx0&Eo&Qd).
destruct(YfcS H env rm s x0 L0 p0 O Om I0 Lx0)as(vx&Ex&Bx).
destruct(YePW ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
pose proof(YePK ie R s _ _ Ii Rk En(YZX s _ _ _ _ Ub Ex))as W.
destruct(YePj p0 ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists(vx-b)%Z;split;[|unfold Y82 in*;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false)by exact(YePa y L0 Uo M0 My).
rewrite(YePe s y _ _ Ml);exact(YZX s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition YfcU(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->exists pv,pval(snd jp)vs=Some pv/\Y82 H p pv.
Lemma YfcV {F} H env rm ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->Y2x R s ->extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->YfcU H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx&I&C);apply andb_true_iff in C as(E1&E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
destruct(YePi s e x o p Pd Ev)as(px&ov&Lx' &Eo& ->).
destruct(YfcS H env rm s x Lx px O Om I Lx')as(vx&Ex&Bx).
destruct(YePW ie R s Ii Rk o _ _ Lb Eo)as(w&Q&a&b&_&Ub&Bo);injection Q as<-;cbn[fst snd]in Ub.
destruct(YePn ie R args s vs true _ U Ii Rk Av Ps)as(pv&u&Pv&Eu&Bu).
pose proof(YePK ie R s _ _ Ii Rk E1(YZX s _ _ _ _ Ub Ex))as W1.
pose proof(YePK ie R s _ _ Ii Rk E2(YZX s _ _ _ _(YePB s _ _ _ _ Ub Eu)Ex))as W2.
destruct(YePj px ov H vx b 0 Hd(proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad&_).
exists pv;split;[exact Pv|unfold Y82 in*;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End QbGk.
Module QbGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP QrB Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 Qey QcV Qr0 Qrw Qko QrB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX QD6 QGS QIf LinDom LinRel Qey.
Local Opaque Yi guestAst evaluate.
Import QHc QbGC QbGD QbGR QbGk.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s/\Y2x(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om&Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(Px&PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YePf s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I&P);destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YePf s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om&Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v&Ev&B);exists v;split;[rewrite(YePc s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v&Ev&B);exists v;split;[rewrite(YePc s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F)pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om&Rk)G P;split;[exact Om|exact(YePt _ _ s(YePX ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om&Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>Yhf s y val k(Ys1 y k K)))as(Om' &Rk').
split;[exact(sepRm_app H _ _ _(YfcT cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(YePt _ _ _(YePl ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k)by(intros k K;exact(YeN k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT[]e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok[]e ie s w Ii(YtF s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om&Rk);destruct Df as(Om' &Rk');split;[exact Om'|].
apply YePt;[|exact Rk'].
pose proof(YePX ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I&Pk);destruct(Gr L I)as(v&Ev&B);exists v;split;[rewrite(YePf s t _ L Pk Kp);exact Ev|exact B].
Qed.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F)args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->Y2x R s ->sepG cell H stat s ->extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->YfcU cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v&Nv&Ev);rewrite Np in Nv;injection Nv as<-.
pose proof(Yfap cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(YeP4 ie s e _ Ii Ev))as B.
destruct(YePn ie R args s vs true _ U Ii Rk Av Ps)as(pv&t&Pv&Et&Bt).
destruct(YePG ie s U c Ii Mx)as(t' &Et' &Bc);rewrite Et in Et';injection Et' as<-.
exists pv;split;[exact Pv|unfold Y82,Ylz in*;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F)f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->YfcU cell H jp vs) /\(forall P,In P(prr f) ->YePo P vs).
Proof.
intros Hd O(Om&Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C&Cr);apply andb_true_iff in C as(_&Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+exact(YfcV cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(YePq ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhf;exact(Ys1 x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YFP se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YGn(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeP3 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(YtF s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeP3 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YtF s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(YdhP g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YtF s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkR];rewrite(Ydhv _ 7 J Cl),!YdNl,ckR_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |apply(sepR_keep H lr _ s u OR);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |refine(Ydhs _ _ u Cl(Ydhz[](p,dec_clock s)(refT[]g J)r u eq_refl _(YtF _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YtF s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(sepR_keep H lr _ s _ OR);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(YdhR se s _ key So);intros x N;rewrite Yhf by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeP2 ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfao cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-;unfold Ylz in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Ys1 key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply sepRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YePW ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(Yfao cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-.
exists l0;split;[rewrite(YePc s _ La(fun k I=>Kk k(fun Q=>YePd key La k M I(eq_sym Q))));exact El|unfold Y82,Ylz in*;lia].
*apply YePt;[|exact Rk'].
refine(YePs ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YoU|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydhp key(lo,hi)ie _ w Ii' Bw).
*apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFP se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yj6 de=None ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(YdhK se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Yfap cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfbW cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(YtF s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y82,Ylz in*;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F)dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof.
intros Hd A O(Om&Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Yfap cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfbW cell isW(fun _ _=>None)alts inS stat[]H env ie s de 1 dst Hd O Og Ii(YtF s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y82,Ylz in*;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F)f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=Yi ->entry_call s f args bd ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true -> (forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r) -> (forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) -> (forall jp,In jp(prel f) ->YfcU cell H jp vs) ->(forall P,In P(prr f) ->YePo P vs) ->chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true/\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQ2 _ _ Rel)).
set(x0:=set_locals(FEMPTY|++ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply Ydhb;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- &I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc&_);apply andb_true_iff in Fc as(Fp&Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] &Eq&I);injection Eq as<- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj&Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv&Pv&B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YePw x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P& <- &I).
destruct(Pq _ I)as(pv&Pv&B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(YePw x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_&Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx&Ck);apply andb_true_iff in Idx as(Idx&Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQ2 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhb;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] &Eq&I);injection Eq as<- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(Ydhe _ _ _ j _ Av Lk)as(xe&Nx&Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(Ydhc ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhd _ _ j _ _ Rel Nj Nv))].
+apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQ2 _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] &Eq&I);cbn in Eq;injection Eq as<- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(YQ2 _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(Ydhe _ _ _ j _ Av Nv)as(xe&Nx&Ex).
destruct(Ip j lo' hi' xe I Nx)as(w&Ew&Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs[] []rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true/\sepH cell H env u/\sepR H lr u/\okIx ix u/\iok ie u/\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs[] []q u Root Ro Rl(okIx_nil _)(YeOy _)Rs R).
+intros y sh args tl s Ry;exact(HAall y sh args tl s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
+intros p s Ry;exact(HGall p s(Ydhf rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs&Av&_).
pose proof(HGall p s(YkG isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr&Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok&_);apply andb_true_iff in Cok as(Cok&_).
apply andb_true_iff in Cok as(Si&Ex);apply existsb_exists in Ex as(al&Ial&Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms&Ci).
assert(Oix:okIx(ixi ie++ix)s)by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->Ylz cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(Yfap cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s _ r a Hd Op Oix Og P(YeP4 ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1&P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v&_&Ev).
destruct(YePu ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w& -> &Bw);exists w;split;[exact Ev|lia]. }
pose proof(YJ _ _ C _ _(YkG isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab&Ob&Sb&Ib&Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=Yi)Hd HS _ _ HRall HRRall _ _ _[]_ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(YkG _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+intros p0 s0 Ry;exact(HGall p0 s0(YkG _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F)dst v:act isW rb start b0 e0(panLang.Store de dv)s ->Yj6 de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F)dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->Ylz cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))D).
Qed.
  Theorem sep_actR_wcall b0 e0 q(s:state 64 F)f args vs:act isW rb start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prel f) ->YfcU cell H jp vs) /\(forall P,In P(prr f) ->YePo P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se&env&lr&ix&ie&Ap&Op&ORp&Oip&Iip&Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(YkG isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End QbGl.
Module QbGm.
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
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qag Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QIB LinDom LinRel QHc.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEw QbGk QbGC QbGl.
Definition YfcW:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)YfcW retsR prelR prrR rrelR[] [] ([],[]) [] [] (bodyof mR)=true/\ forallb(fcheckR isWR ralts(fun g=>memb g rS)YfcW retsR prelR prrR rrelR)rS=true/\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfcX f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)YfcW retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H YfcW start.
Lemma YfcY q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H YfcW u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(Yai _ _(YHI _ _ J)_ _ _ _ C(K _ J)R))in L.
exact(Start g n p I L).
Qed.
Lemma YfcZ:sepH cell H[]start.
Proof. intros x c p[]. Qed.
Theorem Yfca b0 e0 q(s:state 64 F)f args vs:act isWR(bodyof mR)start b0 e0 q s ->YN q f args ->extra.OPT_MMAP(eval s)args=Some vs -> (forall jp,In jp(prelR f) ->YfcU cell H jp vs) /\(forall P,In P(prrR f) ->YePo P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ YfcW retsR prelR prrR rrelR H(bodyof mR)start[] [] ([],[])C Hd HS HAall(proj1 modexp_check)YfcY YfcZ(sepR_nil cell H start)(sok7 start)YfcX(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite YeQW in Q by reflexivity);rewrite YeQV in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z|None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in*.
  Theorem Yfcb b0 e0 q(s:state 64 F)args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->YN q(strlit "bn_divmnu")args ->extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->exists m n,vm=ValWord m/\vn=ValWord n/\w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,vq=ValWord p ->Ylz cell H p(8*w2n m)) /\(forall p,vr=ValWord p ->Ylz cell H p(8*w2n n)) /\ (forall p,vun=ValWord p ->Ylz cell H p(8*w2n m+8)) /\(forall p,vvn=ValWord p ->Ylz cell H p(8*w2n n)).
Proof.
intros A Here Av;destruct(Yfca b0 e0 q s _ args _ A Here Av)as(Pr&Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv&Pv&B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1&Pv1&B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2&Pv2&B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y82,Ylz in*;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y82,Ylz in*;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y82,Ylz in*;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3&Pw&Bp);pvs Pw;unfold Y82,Ylz in*;lia.
Qed.
End Apart7.
End QbGm.
Module QbGn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP QrB Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 Qey QcV Qr0 Qrw Qko QrB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX QD6 QGS QIf LinDom LinRel QHc Qey.
Local Opaque Yi guestAst evaluate.
Import QNW QbGC QbGD QbGR QbGk QbGl.
  Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F)y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(YePz y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>Yhf s y val k(Ys1 y k K)))].
destruct(YdHA s _ _ _ E)as(w&c' &Ew&Ec& ->);cbn[eval]in Ew,Ec;injection Ec as<-.
destruct OR as(Om&Rk).
pose proof(YePK ie(snd lr)s _ _ Ii Rk En(YZX s _ _ _ _(YePL s _)(YePM s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] &Eq&I);injection Eq as<- <-;apply filter_In in I as(I&Nx);cbn[fst snd]in*.
apply negb_true_iff in Nx;assert(Nxy:x0<>y)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite Yhf in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v&Ev&B);exists v;split;[exact(YeQ0 s y w c L0 v Ew ltac:(lia)Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0& <- &I);destruct(Rk L0 I)as(v&Ev&B).
exists v;split;[exact(YeQ0 s y w c L0 v Ew ltac:(lia)Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(YEQ _ _ _ _ E)as(val&Ev& ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
  Lemma Yfcc {F} H j b lr(s u:state 64 F)wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om&Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b||bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P]; [exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(YePy s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&P);repeat rewrite andb_true_iff in P;destruct P as((Px&PL) &Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|unfold Y82 in*;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&P);apply andb_true_iff in P as(PL&Pc).
destruct(Rk L I)as(v&Ev&B);destruct(T L v PL Pc Ev)as(v' &Ev' &B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(Yfcc H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
- destruct OR as(Om&Rk);split.
+intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I&_);exact(Om x L px I Lx).
+intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I&_);exact(Rk L I).
Qed.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->scratchStart<=H/\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Yhf;exact(Ys1 x k K).
+exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+exact(YFP se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,s)K None u H0(or_introl eq_refl)).
+exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+exact(sok_SP se s u So(YGn(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeP3 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(YtF s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeP3 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YtF s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s _ O);intros k K;reflexivity.
+exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+exact(YdhP g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YtF s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydhu(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkL];rewrite(Ydhv _ 7 J Cl),!YdNl,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]]; [apply(Yfaj cell H env _ s u O);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp; [destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj&wj' &Lj&Lj' &Le);exact(Yfcc H j p lr s u wj wj' OR(fun k K=>YeN k(p,dec_clock s)K r u Ev NE)Lj Lj' Le) |apply(sepR_keep cell H lr _ s u OR);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE)] |apply(okIx_keep ix _ s u Oi);intros k K;exact(YeN k(p,dec_clock s)K r u Ev NE) |refine(Ydhs _ _ u Cl(Ydhz[](p,dec_clock s)(refT[]g J)r u eq_refl _(YtF _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YtF s)G Nz:iok _(dec_clock s)) |exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(YdhR se s _ key So);intros x N;rewrite Yhf by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(Yfaj cell H env _ s _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeP2 ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(Yfao cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-;unfold Ylz in*;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)by(intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>Ys1 key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply(sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YePW ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>destruct(Yfao cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YoU;intro Q;injection Q as<-.
exists l0;split;[rewrite(YePc s _ La(fun k I=>Kk k(fun Q=>YePd key La k M I(eq_sym Q))));exact El|unfold Y82,Ylz in*;lia].
*apply YePt;[|exact Rk'].
refine(YePs ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YoU|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(Ydhp key(lo,hi)ie _ w Ii' Bw).
*apply(Y5P key ie s _ Ii);intros k Nk;rewrite Yhf by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YFP se _ key sh val So' Hs)end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\sepH cell H env' u/\sepR cell H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F)dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->Yj6 de=None ->sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz cell H dst(8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om&Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(Ydi0 se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A]; [exact(Yfap cell isW(fun _ _=>None)(fun _=>[])inS stat(fun _=>[])H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(YfbW cell isW(fun _ _=>None)alts inS stat[]H env ie s de(8*n)dst Hd O Og Ii(YtF s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia)D);unfold Y82,Ylz in*;lia.
Qed.
End ProvL2.
End SeparatedL.
End QbGn.
Module QbGo.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcf Qko QbA QJ Qab Qcs SiteTracker QpC SiteEm QN QT.
Open Scope N_scope.
Import QNN QbGC QIA.
Local Opaque Yi evaluate.
Definition Yfcd {F}(en:state 64 F)(a:word 64)(H:N):Prop:=forall de dv s dst v,lreach YZo en(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->Ylz a H dst(8*LENGTH(flatten v)).
Theorem Yfce {F}(en t:state 64 F)a r H:code en=Yi ->H<dimword 64 ->Yfcd en a H ->evaluate(YZo,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0072.QNN.bn_division_sites_checked as(Root&NoBytes&Checked).
destruct dvC_ok as(_&Closed&Stores).
assert(Scope:forall p(s:state 64 F),reached YZo en p s ->lreach YZo en p s \/exists g,In g dvC/\In p(subs(bodyof g))).
{ intros p s R;exact(YdiB YZo en dvC Code(fun f I=>Yso f dvC(proj1(forallb_forall _ _)Root f I)) (fun g f Ig I=>Yso f dvC(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:Yft YZo en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g&G&I)].
+destruct(Bound _ _ _ _ _ L D V)as(Fit& [Low|High]);[apply YZ3;exact Low|apply YeKy;lia].
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g&G&I)].
+pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(YhE YZo en a Code Layout(YZo,en) (reached_root _ _)Checked r t Run).
Qed.
End QbGo.
Module QbGp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP QrB Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QrB.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko QxX LinDom LinRel.
Import Qcf QNN QOb QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbBp QbGk QbGl QbGn QbGC QbGo.
Theorem Yfcf {F}(a:word 64)(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->Ylz a H p(8*w2n m)) ->(forall p,r=ValWord p ->Ylz a H p(8*w2n n)) -> (forall p,un=ValWord p ->Ylz a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Ylz a H p(8*w2n n)) ->Yfcd en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YZo en(DecCall y sh(strlit "alloc")args tl)s0 ->scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeQ8 in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YZo en p s0 ->sepG a H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold Ylz in*;unfold Y82;exists(8*Z.of_N(w2n m))%Z;split;[exact(YePC en 8(lx vm)_(YePM en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold Ylz in*;unfold Y82;exists(8*Z.of_N(w2n n))%Z;split;[exact(YePC en 8(lx vn')_(YePM en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold Ylz in*;unfold Y82;exists(8+8*Z.of_N(w2n m))%Z;split; [exact(YePB en(lconst 8)(lscale 8(lx vm))_ _(YePL en 8)(YePC en 8(lx vm)_(YePM en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold Ylz in*;unfold Y82;exists(8*Z.of_N(w2n n))%Z;split;[exact(YePC en 8(lx vn')_(YePM en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YZX en(lx vn')(lx vm)_ _(YePM en vn' n Ln)(YePM en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(YZX en(lconst 1)(lx vn')_ _(YePL en 1)(YePM en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YZo en C Hd HA HG(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I)) [] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Yj6 de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeQ9]in X;destruct(Yj6 de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem Yfcg {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):code s=Yi ->H<dimword 64 ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->Ylz a H p(8*w2n m)) ->(forall p,r=ValWord p ->Ylz a H p(8*w2n n)) -> (forall p,un=ValWord p ->Ylz a H p(8*w2n m+8)) ->(forall p,vn=ValWord p ->Ylz a H p(8*w2n n)) ->forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:Yfcd en a H).
{ apply(Yfcf a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(Yfce en t a res H Ce Ha Bd Run).
Qed.
End QbGp.
Module QbGq.
Import QQa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QEw QIB Qf2 Qko LinRel QEW QJy QKG QLd QqD Qys Qao QFT QDK QJ Qaf QN QT QG QpC SiteEm QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QAT QbGk QbGC QbGl QbGm Q6v Qacx QbGT QbGp.
Local Opaque Yi.
Local Lemma Yfch {F} (a:word 64)(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YfcU a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->Ylz a scratchStart dst(w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0073.QAT.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0073.QAT.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
change(Y82 a scratchStart dst(0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply YfcR;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma Yfci {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfcU a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->Ypf a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QAT.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QAT.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QAT.memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0073.QAT.memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(Yfch a s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Ylz in Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YdMo(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof ProofBatch0073.QAT.Yqp;lia)ltac:(pose proof ProofBatch0073.QAT.Yqp;lia)ltac:(lia)).
Qed.
Local Lemma Yfcj {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfcU a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->Ypf a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QAT.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QAT.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0073.QAT.memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0073.QAT.memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(Yfch a s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold Ylz in Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YdAT(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0073.QAT.Yqp;lia.
- pose proof ProofBatch0073.QAT.Yqp;lia.
- lia.
Qed.
Local Lemma Yfck {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfcU a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->Ypf a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0073.QAT.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0073.QAT.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0073.QAT.buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0073.QAT.buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
apply(YGI s _ _ _ ls rt a Code Enter).
exact(Yfbd s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD(Yfch a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import Qayb QbET QbA QIA Qp8.
Theorem Yfcl {F}(caller:state 64 F)args ls rt ev c:code caller=Yi ->QJ.entry_call caller mR args(bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n c<w2n ev ->let en:=set_locals ls(dec_clock caller)in(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->sepG c scratchStart YfcW en ->Ypf c caller(bodyof mR)ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0073.QAT.modular_portable as Port.
pose proof ProofBatch0073.QAT.Yqp as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=Yi)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(YeQf isWR(bodyof mR)en c Ce(checked_callee _ _ _ _ _ _ C Entry) (YeQj _ _ _ _ _ _ C Port Entry)_ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(Yj6 de)as[k|]eqn:K end.
*exact(YeQl caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev(YkG _ _ _ _ _ _ _ A)Fr Out K D V).
*destruct(sep_actR_store c isWR ralts _ YfcW retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check) (YfcY c scratchStart en Ce Statics)(YfcZ c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)YfcX(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst v A K D V)as(Fit& [Under|Over]); [apply YZ3;exact Under|apply YeKy;lia].
+intros dst D E;destruct(sep_actR_byte c isWR ralts _ YfcW retsR prelR prrR rrelR scratchStart(bodyof mR)en[] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check) (YfcY c scratchStart en Ce Statics)(YfcZ c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)YfcX(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 _ _ s dst A D)as(_& [Under|Over]); [subst c;pose proof(YeON dst);lia|exact(YeKz c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en C _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS ProofBatch0073.QAT.modular_helpers b be p s f actual C ProofBatch0073.QAT.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(Yfca c scratchStart en Ce Hd(N.le_refl _)HAall Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold ProofBatch0073.QAT.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run c).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev C Port Entry Ev _ _ AtSite)as Current.
apply(YGI s _ _ _ als art c Cs Enter).
exact(YfU6 s actual bd als art ev c Cs Current Enter Fr Out).
*exact(Yfck s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(Yfci s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*exact(Yfcj s actual vs bd als art c Cs Enter Operands(Relative _(or_introl eq_refl))).
*pose proof(ProofBatch0073.QAT.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0073.QAT.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(Yfcb c scratchStart en Ce Hd(N.le_refl _)HAall Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
intros rr t Run _;exact(Yfcg c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End QbGq.
Module QbGr.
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
Import QT QN Qae Qad Qcr QaD QQ.
Import list.
Import QJ Qag Qav Qpa Qc7 QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qak QYJ Qab QaxM QaxN.
Open Scope N_scope.
Import Qayx Qvk Qaf Qcx QH4 QaxL QjP.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)YFh=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Yfcm {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yn t hp/\ w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct YeIu as(Checked&Good).
destruct(YeIr _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u&last&Path&At&_&Tail).
destruct(Ykp _ _ _ _ _ Path _ _ Tail)as(z&Same&Exit);rewrite Run in Same;injection Same as<-.
destruct(YfM _ _ _ _ _ Path)as(c&Prefix&SameGlobals).
destruct(Yag8 YAd YJO _[]Good s c None M A(fun k I=>False_rect _ I)Prefix Logic.I)as(key&fp&sp& (H&_) &Base&Limit&_&_&_&Al&_).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YaE(Ymg Yeu 32)_ u last ret eq_refl Tail)as(b&Key&Rest).
destruct(Ytr u b Yeu 32 key C H Limit eq_refl Key)as(Grow&High&_&G).
set(next:=Yab key(n2w 32))in*.
destruct(YaE(Ymg(strlit "pre_hdr_buf")96)_ b last ret eq_refl Rest)as(y&Header&End).
assert(P:Yn b next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytr b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' &High' &_&G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists next,(Yab next(n2w 96));split;[|split].
- change(FLOOKUP(globals(Yj t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(Yn(Yj t)(Yab next(n2w 96)));rewrite Exit;change(Yn y(Yab next(n2w 96)));unfold Yn;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma Yfcn {F}(s t:state 64 F):mapped s ->YZ s ->evaluate(YSG,s)=(None,t) ->exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\Yn t hp/\w2n hdr+96<=w2n hp<=w2n Yy.
Proof.
intros M A Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&z&Args&Look&Ev&_& ->).
assert(Fn:FLOOKUP Yi(strlit "evm_init")=Some([],(Yh guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Yfcm(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem Yfco {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSG,s)=(None,t) ->reached YFh t p u ->YeWL p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaK(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(Yfcn s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yai _ _(YHI header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(YnQ YFh t(w2n key+96)Ct _ YeWL(proj2 block_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma Yfcp {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YeWL Y3P a&&arena_check YAd a)xs=true ->mapped e ->YZ e ->YeWL p=true ->reached(YRP xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeWN YSG YFh e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(Yfco e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeWN a(YRP rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAd YJO _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem Yfcq {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YeWL p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRP YeJ0))en p u)in Tail.
destruct(YeWN YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(Yfcp YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy4 en mid M Base Mem)Mark Rest).
Qed.
End QbGr.
Module QbGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 QbP QbF QgN QaA Qak QQ QY Qdm QaX QG.
Import SourceSemantics.
Import Qah Qfc QaT QG.
Import Qvk Qaw Qcr QnX QaD QfA Qfl.
Local Opaque guestAst Yi evaluate.
Import QbGr.
Theorem Yfcr input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YeH st ->exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\ exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root _ _ last v(reached_root _ _)Run)as(u&stop&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached QG.entry_call start(Ymg(strlit "bs")80)u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(Yfcq start u(Ymg(strlit "bs")80)M(Yac _ _ _ D)eq_refl AllocAt)as(hdr&Header&bs&Ptr&Low&High).
pose proof(YJ _ _(proj1 M)_ _ Creation)as Cu.
destruct(YaE(Ymg(strlit "bs")80)YCo u stop v eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_&_&_&Gl).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(Yap _ _(proj1 QnX.block_pointer_after_init) (YCo,mid)Cm ltac:(vm_compute;reflexivity)_ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps YQj=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(Yap _ _(YHI _ _ Member)(YQj,u)Cu(Checked(header_key,96)Member)_ _ Whole).
exact Header.
Qed.
End QbGs.
Module QbGt.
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
Import QT QN QG QJ Qao.
Open Scope N_scope.
Import Qab Qaj QbFw.
Import QbFx Q8B QaP QfZ QrX Qys Qaq Qf2 QMf QaS Qaf Qae Qcf.
Local Opaque evaluate Yi.
Definition Yfcs {F}(head:state 64 F)(floor a:word 64):Prop:=forall site s args ls rt p f actual als art,reached(Yh guestFn_frame_start)head site s ->YN site(strlit "run_precompile")args ->QJ.entry_call s(strlit "run_precompile")args YhR ls rt ->let en:=set_locals ls(dec_clock s)in reached YhR en p en ->YN p f actual ->YpT f=true ->QJ.entry_call en f actual(Qf2.bodyof f)als art ->let entry:=set_locals als(dec_clock en)in code entry=Yi ->Yx entry=Yx head -> (forall z y sh xs tail,reached(Qf2.bodyof f)entry(DecCall y sh(strlit "alloc")xs tail)z ->exists hp,Yn z hp/\ w2n floor<=w2n hp<=scratchStart) ->Ypf a en(Qf2.bodyof f)als.
Lemma Yfct {F}(head:state 64 F)floor a:code head=Yi ->YaK(w2n floor)(globals head) ->Yfcs head floor a ->Yfa9 head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(YJ _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in*.
refine(YfEK en t r(Yja a(memory s a))Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfaC en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qcf.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(YeOi(set_locals als(dec_clock en))z f _ y sh xs tail Name Code _ Visit).
change(YaK(w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End QbGt.
