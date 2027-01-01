From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0004 ProofBatch0038 ProofBatch0037 ProofBatch0081 ProofBatch0012 ProofBatch0040 ProofBatch0025 ProofBatch0073 ProofBatch0039 ProofBatch0046 ProofBatch0032 ProofBatch0024 ProofBatch0066 ProofBatch0023 ProofBatch0022 ProofBatch0067 ProofBatch0036 ProofBatch0057 ProofBatch0063 ProofBatch0021 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0013 ProofBatch0056 ProofBatch0035 ProofBatch0008 ProofBatch0058 ProofBatch0082 ProofBatch0074 ProofBatch0079 ProofBatch0044 ProofBatch0051 ProofBatch0083 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0084 ProofBatch0043 ProofBatch0070 ProofBatch0045 ProofBatch0078 ProofBatch0086 ProofBatch0041 ProofBatch0026 ProofBatch0034 ProofBatch0061 ProofBatch0089 ProofBatch0085 ProofBatch0080 ProofBatch0029 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0072 ProofBatch0060 ProofBatch0069 ProofBatch0019 ProofBatch0068 ProofBatch0075 ProofBatch0087 ProofBatch0088 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
Module Qte.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ QaI.
Import asm.
Import QaN Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qbb QaI QaN QU QaA Qao QZ Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3 QbW Qcn Qej.
Import QT QN QU Qb9 Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ Qak Qaq QbK Qnb Qk1 QDC Qa3.
Import Qmr QeU QaI QaN Qmn Qbz Qcn Qej QaG QU2 Qkj.
Import ProtectedGlobal QAe.
Import Qhz QdS Qar QAt.
Import Qa2 Qb9 QCS QlD QeL Qbc QbD QQ QBj QaA Qi7 SiteTracker Qbn Qaj QNz Ql9 Qgz Qub Qo3.
Import Qaa QbE Qff Qac QY Ql8 Qwi QbW.
Import SourceSemantics.
Import Qgz Qab Q62 Qbu QbDu QaI Qa2 Qcl Qsa QNz Ql9.
Import QAe QdS Qar QbE QBj Qjy QqB QgS QkX Qbc QfP QlW Qb9 Qff QbD QaN Qbb SiteTracker.
Import QFI QaM.
Import Qoa Qbo.
Import QNz QBj QaM QfP QeL QZO.
Import Qmk Qj4 QaN Q62 Qau Qa8.
Import QDC QPj QjT Qbq QaR.
Import QaP Qa6 Qmn Qcl.
Import Qaa.
Import QaA.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz Qac QFf QaG.
Import QD7 Q2f Qkj Qej QRI Qwi Qbu Qub Qbb QbW Qgz Ql9 QAt Qbz QmG QQa Qjy QbD Qar.
Import QSE QlW QuM Qbc Qcx QjP QCS Qqh QbDu Qpm Qsa.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL QZ Qak QBG QQ QbK Qcu QsL QU5 QY Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qbn Qa9F Qa3 Qb9 Qao QaI QE6.
Import Qa2 ProtectedGlobal Qa3D Qaj.
Import QbF2 QsY QDc QRN Qkg QVd Q3F QdS QbE Qcn.
Import Base.
Import Qbo QT QaM QbZ QQ QSV QN QJ.
Import QDc QVd Q49 QCS.
Import QbO1 Qkg Qsa Qky Qxy QbF8 QVm QRN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yqf {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B&P);exact(conj(Ysj o x y ev rec E B)(Yee x y ev E P)). Qed.
Lemma YhJ {F}(o x y:state 64 F)ev rec:Yj y=Yj x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(Yqf o x y ev rec(f_equal(@Yx F)E)). Qed.
  Lemma Yfxh {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx&Bf).
split;[exact(YfxE s t o ev rec Fe Gap Gl Kp Bx)|].
apply(Yjs s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yl;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
  Lemma Yfxi {F} root(start:state 64 F)ev rec site f args:mapped start ->YH ev ->YcP f=true ->YN site f args ->YcR root start(fun x=>Yjo x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd8t ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCt f Check))as K.
exact(YbK key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yg8 z ev ->Yae z ev ->Yjo z ev rec)by(intros St Buf;split;[unfold Ya7;tauto|exact Buf]).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9D x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ydbz x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yee x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YEj x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yee x _ ev eq_refl Gx)).
Qed.
Lemma YXD {F} root(start o:state 64 F)ev rec site f args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcR root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx&Px)Enter Body Fl.
pose proof(YkU root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(Yfxi root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.
  Lemma Yfxj {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcR root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfxT(set_locals ls(dec_clock x))z ev _ YbOU r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(Yfxh x z o ev rec Fe Gap(YfXr(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
  Lemma Yfxk {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run Flow.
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
split.
- apply(Yfx8 x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Ykh List.In]in*;tauto.
- apply(Yjs x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yl;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(unfold YnG in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold YnG in I;cbn in J,I;intuition lia.
Qed.
  Lemma Yfxl {F}(x z o:state 64 F)ev rec a e r:Ywn[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(Yfxh x z o ev rec Fe Gap(proj2(Ybm _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
  Definition gcw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->YN site f args ->YcR q s(qbb o ev rec)site f args.
  Lemma Yfxm {F}(s t o:state 64 F)ev rec stmt r:Yjp YfY9(effect_function gc_bnd 5)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yqf o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->YN site f args ->YcR stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(YXD stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(Yfxj stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(YfxV stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YBB stmt s Q Transfer _(Yp0 stmt s Q Transfer gc_bnd Calls M 5)M YfY9 _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfY9,YfXk in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfXi in Rc;subst q.
exact(Yfxk x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfx9 x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfQx x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(Yfxl x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
  Lemma Yfxn {F}(en u last o:state 64 F)ev rec c a b ret:Yjp YfY9(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbU en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbU en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yfxm u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yfxm u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma Yfxo {F}(en u last o:state 64 F)ev rec c a b ex:Yjp YfY9(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbU en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbU en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yfxm u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(Yfxm u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
  Definition Yfxp {F}(o:state 64 F)ev rec(en:state 64 F):=gcw o ev rec(before_mark gc_m1 YbU)en/\ (forall q s,reached YbU en q s ->gcw o ev rec q s) /\ (forall s,reached YbU en Yhs s ->gcw o ev rec(before_mark gc_m2 Yhs)s).
  Theorem Yfxq {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yfxp o ev rec en ->qbb o ev rec en ->evaluate(YbU,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached YbU en Yc4 u/\qbb o ev rec u/\ evaluate(Yc4,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(Yhd _ _ _ _ C1 _ _ _ _ _(reached_root YbU en)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxm en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Yqf o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yfxn en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YhJ o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(Yhd _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(Ykr _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfM _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yfxm m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Yqf o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(Yfxn en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YhJ o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem Yfxr {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yfxp o ev rec en ->qbb o ev rec en ->evaluate(YbU,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached YbU en Yc4 u/\qbb o ev rec u/\ evaluate(Yc4,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YEM _ _ _ C1 YbU en en t _ ex(reached_root YbU en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(Yfxm en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxm en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Yqf o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yfxo en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(YhJ o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YEM _ _ _ C2 YbU en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(YhJ o last t ev rec Exit(Yfxm m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Ykr _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfM _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(Yfxm m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Yqf o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(Yfxo en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(YhJ o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem Yfxs {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL o ev rec)site f args) -> (forall site f args,YfY6 f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark YjF(Yh guestFn_op_create),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjp Yni(effect_function YfY7 5)(before_mark YjF(Yh guestFn_op_create))=true)by exact create_prefix_checked.
refine(YBB _ e Q T _(Yp0 _ _ Q T YfY7 _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfY7 in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfY5 in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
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
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgX YjF _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(YdB Yia(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfxF x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
  Theorem Yfxt {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall site f args,YfY6 f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create)e YbU en ->Yfxp e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create)e Yc4 u2/\qbb e ev rec u2/\ evaluate(Yc4,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhd _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxs start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYC u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yfxq en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QFI.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
  Theorem Yfxu {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(YdB Yia f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall site f args,YfY6 f=true ->YN site f args ->YcR(before_mark YjF(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create)e YbU en ->Yfxp e ev rec en) ->YaC e ev rec ->Yae e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create)e Yc4 u2 ->qbb e ev rec u2 ->evaluate(Yc4,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YEM _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfxs start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxs start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYB _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYC u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Yqf e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(Yfxr en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(YhJ e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(YhJ e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(Yfxq en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(YhJ e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOC post w' e ev rec QFI.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ys7 QFI.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YhJ e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfxf u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4R _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End Qte.
Module QbO2.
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
Import Qbb Qao QZ Qa6 Qaa QN QT QnJ.
Import Parameters SourceSemantics.
Import QaZ Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QN Qbd QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import QZ QDC Qa3.
Import Qbz.
Import Qbs.
Import Qbb Qa6.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QdS QAt.
Import QlD QeL Qi7 SiteTracker Ql9 Qgz Qub Qo3.
Import Qaa QbE Ql8 Qwi.
Import SourceSemantics.
Import Qab.
Import QbE SiteTracker.
Import QT QN QZ Qao Qoa QaZ QaM Qaa QJ.
Import MessageFields.
Import QdS Qkj Qa6 QDC Qwi Qkt QPj QjT QaR Qa4 QRI Qbb.
Import FrameIterationWork Ql9.
Import QAt Qbz Qgz Qa3 Qub Qbq.
Import SourceSemantics Parameters.
Import Qau Qa8 QwY Qjf QiS Qjz.
Import Ql9 Qfs Qgz Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qub QaP Qa6.
Import Qaa.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa QbE.
Import QaM QeL QZO.
Import QbF2.
Import QN QT QJ QPa QPO Qoz Qtb QbL QZ QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6.
Import ProtectedGlobal Qa3D.
Import QAt.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEK Ql9 QdS QbE Qub.
Open Scope N_scope.
  Lemma YDt {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YdO origin s ev rec ->Yae s ev ->YdO origin t ev rec/\Yae t ev.
Proof.
intros Fr Gap Gk Mem(Sx&Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(YKQ s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(Yjs s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold YnG in I;unfold Yl;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbO2.
Module QsF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao QZ Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3.
Import QT QN QU Qa2 Qbd QaP Qao QZ Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ Qak Qaq QaF QDC Qa3.
Import Qbm Qc2 Qbz Qae QaK QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt.
Import Qa2 Qad QlD QeL QbD QQ Qi7 SiteTracker Qgz Qub Qo3.
Import Qac Ql8 Qwi.
Import SourceSemantics.
Import QaF Qgz Qab Qbu Qa2 Qbm Qcl QaD.
Import QkX QlW QbD Qbb SiteTracker.
Import QaM.
Import Qoa Qbo.
Import QaM QeL QZO.
Import Qmk Qj4 Qau Qa8 QcN.
Import QDC QPj QjT Qai Qbq QaR Qah.
Import QaP Qa6 Qcl.
Import MessageFields.
Import QbM QwY Qjf QiS Qjz Qac.
Import QD7 Q2f Qad Qkj QRI Qwi Qbu Qub Qbb Qae Qgz QAt Qbz QmG QQa QbD.
Import QlW.
Import QN QT QJ QU QPa QG QPO Qoz Qaq Qtb QbL QZ Qak QBG QQ Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qc2 Qbm Qao QiF QE6.
Import Qa2 ProtectedGlobal Qa3D.
Import QbF2 QaD Qkg.
Import Base.
Import Qbo QaM QbZ QSV.
Import Qkg QN QT QJ QG QQ QaT Qae Qad Qab QU QZ Qh7 Qhx Qbk QaD QaX Qak Qac QbL Qbb QaK Qg7 Qau.
Import Qa8 QcN Qas.
Import words alignment.
Import panSem.
Import QaK Qau QaT Qae Qad.
Import SourceSemantics Parameters.
Import Qai.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qah QaT QG QZ QU Qac Qak Qhf QaD Qbo QbY Qab Qau Qfw Qa8 QaK Qbs.
Import Ast HostMemory.
Import Qah QG Qak QLu QaM Qbo QIL QbD Qadp.
Import QaD QU QQ Qn9 Qac QJ Qab Qg7.
Import Qbu.
Import Qaq Qbk Qao.
Import QN QT QnJ QZ QaK Qau Qa8 QaT Qae Qad QcN Q9a Qbs.
Import extra.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 Qbk QaT QZ Qbo Qac QaYE.
Import Qbs.
Import QaK QN QT Qad Qae Qak QaD QG QQ QbD QJ QaM Qab QU Qb9o QbM.
Import option.
Import Qa2 ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb Qa2 QaM QvB.
Import Qaq Qae Qc7 QkC QU2 Qbs Qad QlD QeL Qo3.
Import Qbq Qai QG QbF2 QbM Qak Qbd QaF Qos Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker Qab.
Import Qbo QAt QEK.
Import Qah QPj QbD.
Import ProtectedGlobal.
Import QlW.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU QZ Qao QQ Qbu Qa6 Qgz Qub Qbb Qa3 Qard QJ Qac Qcl Qbm QiF Qc2.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QG QZ QfG QaH Qa4 QaR Qab QaD Qak.
Import QaF Qac FrameIterationWork Qbd.
Import Qbq QaX Qcu Qeg Qai.
Import Q0J Qah QbCU QbCY QbCX Qgk QbD Qaq Q9c QbCP.
Import Qa2 ProtectedGlobal.
Import QT QN QJ Qao QU QQ QbCe Qo7 QbCk Qi7 Qbm Qc2 Qcl QiF Qard Qbu Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3 QAt Qbz QaK Qbb.
Import list.
Import QbDS QV5 QbD Qbz QAt QdL Qqo.
Import Qmk.
Import QiF Qj4 QfR.
Import QG5.
Import Q4M QT QN QU QZ QQ Qa6 Qao.
Import ProtectedGlobal Qa2 Qab.
Import QPr QD7.
Import ffi.
Import Qzk Qex QvO.
Import QPr QnJ.
Import Qit.
Import QD7 QsL.
Import Qbs Qh5 Qbb Qgn.
Import QaP QQM QXJ QadP Qwi Qgz QbC8 QlW.
Import QbD2 Q9c Qfs Qkj Qbz Qkf.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7 Qak QaX Qac Qhf QbY Qfw Qa8 QiF Qc2 Qa3 Qoa Qcl Qa2 QLu.
Import QbD QIL.
Import Q0h.
Import QaH QaF FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QT QU Qj4 QbL Qbd QsC Qmk.
Import MessageFields.
Import QG5 QQ.
Import QZ Qab Qae.
Import Qah QG Qbm Qa6 Qai Qbq Qad Qos Qkl Qau Qbk QaD QCb QSK QEK Qub.
Import QaK Qg7 ProtectedGlobal.
Import QcN Qbu QaT Q6N QJ QaM Qbo QN Qaq Qao Qgv Qte QOl QbO2 QjI Qod QkX QbM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YYo {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(Yh guestFn_htab_set,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbN k _(YbK k 7)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
  Theorem Yfxv {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yq r) ->YaS s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeWs en fin hp r addr(n2w 1)rv(Yij s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YYo en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDt o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(YhJ o fin t ev rec FrT(conj Bf Pf)).
Qed.
  Theorem Yfxw input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y5F input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMC en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YDt o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Lemma Y40 {F}(s t:state 64 F)ex:panSem.code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(Yh guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(YBb _(Yn2 16)_ Ck s t ex C Run).
Qed.
  Definition Y63 {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yl x ev 168=Word(Yq r) /\ YaS x hp r/\Yn x hp/\w2n hp<=w2n Yy/\Ya x(strlit "addr")addr/\w2n Yy<=w2n rec.
  Lemma Yfxx {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y63 rec(set_locals ls(dec_clock x))) ->YcR root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqf o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfxv(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y40(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
    Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yam en bs pl rows n bo arr tx log builder msg fence first/\account_key_phase true en tx key/\Ya en(strlit "addr")key.
  Lemma Yfxy input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\ ga_rt(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yqf o x _ ev rec eq_refl Ix).
destruct(Yfq _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yfxw input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
  Lemma YPu {F}(x:state 64 F)site f args p ls rt:YN site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.
  Lemma Ys8 {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->reached(before_mark mark body)e site x ->YN site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->lower<=clock z/\reached Yz a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgX mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached Yz a p(set_locals ls(dec_clock x)))by exact(reached_child _ _ _ _ _ _ R'(YPu x site' f args p ls rt H' Enter)).
pose proof(Ya8 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End QsF.
Module QbO3.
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
Import QbNO QzT Qui QFj QbNg QbNy QbFM QbFK Qas QT QU Qbe Qec Qw6 Qvx QgY QaE QQ Qa9 Qab QN SiteTracker Qay Qby QH0 QaA.
Import QbNr Qb9j QtS FirstDirectRows QEr QbNN.
Import QbNz Qjo QEg QbNs QbO0 QbFL Qao Qcn QsF Qac QanD Qad QJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCF mid/\ evaluate(YCF,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ (forall ev rec,YH ev ->Ya7 c ev rec ->Ya7 mid ev rec) /\ Ya mid(strlit "addr")addr/\Yfn mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCh)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFK c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y5k _ _ _ _ _ Mark))). }
pose proof(YeVr c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yfx6 c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qw6.YeWu)as ->.
exact(eq_trans(YYo(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I) (f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfYh x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhb c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yfwn c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiX c c1 bs addr eq_refl Key))as Kz.
exact(Yfwo x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yhb z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (YiX z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5j c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx4 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx2 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD1 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbO3.
Module QbO4.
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
Import QaD QbFM QT QU Qbe QaM Qax Q6U QJ Qab Qbk QN Qgb Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup") [panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Ycu).
Lemma Yfxz {F} root(start s t:state 64 F)tail val:reached root start(Seq hit tail)s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Theorem Yfy0 {F} root(start s t:state 64 F)addr val:reached root start YCF s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(YCF,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start Ycu before/\evaluate(Ycu,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yzj _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YdzW st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(Yfxz root start after last(Seq lookup(Seq hit miss))val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same Frame). }
destruct(YaE lookup _ _ _ _ eq_refl More)as(step&Call&Next).
assert(Visit1:reached root start(Seq hit miss)step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:Yj step=Yj s/\Ya step(strlit "addr")addr).
{ destruct(Yqm _ _ _ _ _ Call)as(vv&pc&ll&sh&v2&u&_&Lk&R& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(YdzW(set_locals ll(dec_clock after))u v2 C0 R)Frame)|apply Yat;[discriminate|exact K]]. }
destruct Data as(Frame2&K2).
destruct(Yfxz root start step last miss val Visit1 Next)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(YaE record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ycu before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydi step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbO4.
Module QbO5.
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
Import QzT Qui QFj QbNx QbFM QbO3 QbO4 Qas QT QU Qvx QaE QQ Qa9 QtS Qac Q6U Qgv QJ Qab QN SiteTracker Qay Qby.
Import Qb9j QbNz Qjo QEg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yfy1 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->G last/\R last) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&_&A&Km&Cm&Gm&Rm).
apply(Move last t Close).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfy0 YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yfwz head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ last Exit).
pose proof(Yfx5 mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (YiX mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFm _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End QbO5.
Module QbO6.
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
Import QDs Qau Qa8 Qat Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B Q5c QqS QIz Qab QaT QU.
Theorem Yfy2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 32=Word aw ->YiE s aw addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpW s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(Yr5 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaJ)=Word(Yq q))by(change(Yl(Yj en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 32=Word aw)by(change(Yl(Yj en)tx 32=Word aw);now rewrite Entry).
assert(I:YiE en aw addr)by(change(YiE(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(YepJ en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(Y0v en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yemj en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(Yr5 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End QbO6.
Module QbO7.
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
Import QDs Qau Qa8 Qat Qa0 Qdi QaT Qbl QZ QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaC QbU QJa Qln Qe3 QIz QYG.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfr Qb4B Q5c QIz Qab QaT QU QbO6 Q6U QAG Qb7s Qb7q Qg8 Qb6W.
Theorem Yfy3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv(wanted:word 64->Prop):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in let post:=fun u v=>(tables v/\YbI v msg) /\Ym3 u v tx wanted in mapped s ->tables s ->YbI s msg ->Ya s(strlit "addr")addr ->Yl s tx 32=Word outer ->YiE s outer addr -> (forall a,wanted a ->exists b n,owns b n/\YC b n a) -> (forall u v,reached(Yh guestFn_get_pre_tx_storage)s Ycu u ->Ya u(strlit "addr")addr ->tables u ->YbI u msg ->evaluate(Ycu,u)=(Some(panSem.Return rv),v) ->post u v) ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,Yj v=Yj u ->tables u ->tables v).
{ intros u v E;apply Yr5;exact E. }
destruct(YdzX _ s s t addr rv(reached_root _ _) (proj1 M)A Run)as[E|(en&fin&before&last&v&Site&Entry&Key&Mark&Back&Local&Reach&Tail&Exit)].
- exact(conj(conj(Frame s t E I)(YnT s t msg E Sep))(YFb s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:Yl en tx 32=Word outer)by(change(Yl(Yj en)tx 32=Word outer);now rewrite Entry).
assert(Re:YiE en outer addr)by(change(YiE(Yj en)outer addr);now rewrite Entry).
pose proof(proj1(Yfy2 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(Yeyc en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(YnT s en msg Entry Sep)Key Mark)as Sf.
destruct(Yeye en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields&Words).
assert(Obs:Ym3 en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b&len&O&Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(YnT fin before msg Back Sf)Tail)as((Tl&Sl) &Ol).
split;[exact(conj(Frame last t Exit Tl)(YnT last t msg Exit Sl))|].
eapply Yvc;[exact(YFb s en tx wanted Entry)|].
eapply Yvc;[exact Obs|].
eapply Yvc;[exact(YFb fin before tx wanted Back)|].
eapply Yvc;[exact Ol|exact(YFb last t tx wanted Exit)].
Qed.
End QbO7.
Module QbO8.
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
Import QjQ Qau Qfw QaT Qa8 QT QJ QaP Qb2 Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit Qab QJ.
Open Scope N_scope.
Import Qa8 Qa7 Qyo Qag QzR.
Local Abbreviation YhC:=(Yh1 true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydx YhC=true/\keeps_key(strlit "ts")YBj YhC=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6Z.
Import panLang.
Import Qar3 Q6U.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))YdzY.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycu) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QbO8.
Module QbO9.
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
Import Qan.
Open Scope N_scope.
Import alignment.
Import QjQ Qau Qfw Qae QaT Qa8 QY QQ QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QQ Qac Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa8 Qa7 Qyo Qag QzR QG.
Local Abbreviation YhC:=(Yh1 true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydx YhC=true/\keeps_key(strlit "ts")YBj YhC=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qac Qb6Z.
Import panLang.
Import QasH Q6U QG Qan Qaw Qah Qai QbO8 QbN9 QayK QbX Qct.
Theorem YDR input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yn s hp ->w2n hp<=w2n Yy ->Ya6 start ws ->Yb0 s hp ws item ->Yav X item ->lower<=clock(snd(evaluate(Ycu,s))) ->YFU s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YeMQ start s X lower M(Yac _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(Yfuy input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yq item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QbO9.
Module QbOA.
Import Qau QcY Qd1.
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
Import list.
Import pan_commonProps.
Import Qjo QzT QbNw QbFM QbO5 Qb9e Qas QT QU Qan Qvx QaE Qno QQ Qa9 QtS Qac Qai Q6U QJ QbX QY QN QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfy4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfn c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)item ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(Yfy1 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf3c input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YDR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YDR input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfwx before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbOA.
Module QbOB.
Import QcY Qd1 Qau Qb9e.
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
Import list.
Import pan_commonProps.
Import QEg Qjo QzT Qui QbNu QbNv QFj QbNw QbOA Qh1 Qas QZ QT Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfy5 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yav(YKr pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfwu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Yfwv h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(Yfww x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(Yfy4 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QbOB.
Module QbOC.
Import QaC Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qk1 QeU Qbc QbNk QtO QNq QFj QbIP QbNh QbIS QbIR QZ QT Qa2 QDD Qvx Qaa QbK Qao QEK QaG QgY QaE QaU QrD QQ Qa9 QzB QfP Qac QdK Qko Qcn QJ Qaj QfM Qb5R QY QN QyK SiteTracker QG QLm Qay Qby Qae Qad.
Import QbNi Qb9D Qb2 QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfy6 {F}(s t:state 64 F)ev rec:YH ev ->Ya7 s ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ya7 t ev rec.
Proof.
intros(Lo&Roof&_) (V&C&B&Stack)Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Definition Yfy7 bs pl rows n bo arr tx log builder fence first(kb:word 64)a:Prop:= (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YC b len a.
Lemma Yfy8 bs pl rows n bo arr tx log builder fence first kb a:w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n fence ->YC tx 72 a \/YC fence(w2n first-w2n fence)a ->Yfy7 bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold YC in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.
Example stack_storage_key:forallb(preserves_key(Yag true)7)Y5y=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfy9 {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:let Q:=fun x=>YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->Ya7 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,Yfy7 bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya7 t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YC tx 72(tx+n2w 64)%w)by(unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfy7 bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YC in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfy7 bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya7 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YfwV h x y bs pl rows n bo arr tx log builder msg fence first PairX(YfwU x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiI x y ev rec E Current)]. }
refine(YzE x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y3j(Yh guestFn_op_tstore)h P Move YMj _ M tstore_checked r t(conj Rows(conj(YfwW h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMj in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEI _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YfwV h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfwU x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCt f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCt f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7P x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YfwV h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf2T x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold YbC;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfy6 x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVi h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
pose proof(Yfy6 x z ev rec Fr Current(Yfgi x z args b ls rt o C En Body) (Yfgm h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeZ(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(YfwT start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qko.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfy8 bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcX x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(YfwV h x z bs pl rows n bo arr tx log builder msg fence first PairX(YfwV x en z bs pl rows n bo arr tx log builder msg fence first(YfwW x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbOC.
Module QbOD.
Import QcY Qd1 Qb9e Qau.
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
Import list.
Import pan_commonProps.
Import panLang.
Import Qk1 QeU Qbc Qjo QbNO QtO QLz QzC QNq QbNi QzT QbNj QbNm QbOB QbIT QbNu QFj QbNw QbIP QbOC Qh1 Qas QZ QT Qa2 Ql9 Qan Qvx Qao QaE QaU QdH QQ QbM Qa9 QzB QfP QtS Qac Qai QdK QJ QbX Qaj Qb5R QY QN SiteTracker QG QLm Qay Qby Qae Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfyA input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yid h ev rec ->YQ4 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\R t/\YdO h t ev rec/\Yik h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfgr h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y/\R y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Gx&Rx).
assert(Op:YlS x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzE x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(Y3j(Yh guestFn_op_sload)h Q Move YO1 _ M sload_checked r t(conj Gh Rh)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YO1 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAm f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEI _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbK _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCt f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxE x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbK key 7 f((proj1(forallb_forall _ _))Check f(YCt f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxk guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Yfwd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:YeZ f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Yfy5 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+assert(Allowed:YHc f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Yfwt head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&_).
exact(conj Gz Rz).
Qed.
End QbOD.
Module QbOE.
Import Qau.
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
Import extra.
Import QzC QzT Qui Qas QT Qao QJ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
End QbOE.
Module QbOF.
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
Import QZ QT QU QaNG QaVG Qan Qaa Qah Qa7 Qbg Qbp QQ Qhe QJ QgN QaS QN QaW7 QaW8 QaW5 QaVo QaVp QaW9 Qgu QG Qak QaA Qar Qao7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma YfyB {F}(s u:state 64 F)high:mapped s ->YZ s ->YaK high(globals s) ->reached YcQt s YeH u ->exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(YclJ(panLang.Call(Some(None,None))(strlit "state_init")YFS)YcRO s YeH u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(YclU z u(proj1(YI _ _ _ _ Init M))Rest)as<-.
destruct(YbM _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ydsc(set_locals ls(dec_clock s))mid val M A Call)as(hp&ws&bs&item&_&_&_&_&_&In&Cache).
destruct Floor as(ptr&H&Low&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as<-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.
Theorem YfyC input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists pl ws,Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YcwL input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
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
destruct(YclS db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(YfyB z u _ Mz Az Fz Rz)as(ws&Wstate&Wfloor).
destruct(YclT z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(YclU last u(proj1 Ml)Rest)as ->.
exists pl,ws;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End QbOF.
Module QbOG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qho QhU QbOF Qag QU Qan Qah QafP QgD QaXa Qb1k Qb1o Qb1n QaX QbH QQ Qac Qai Qef Qaf QaZ6 QJ QaZ5 QN Qb1m QG Qgr Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import extra.
Definition YfyD {F}(s:state 64 F)(pl:word 64):=exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.
Lemma header_payload_world input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->Ya h(strlit "si")si ->memory h si=Word pl ->YfyD h pl.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeW _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yehc input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YJ _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
destruct(YfyC input ctxt s0 k st D At)as(p&ws&Hp&W&End).
unfold Ya in P,Hp;rewrite P in Hp;injection Hp as<-.
exists ws;rewrite G;auto.
Qed.
Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yyo h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Ygo bindings rt ->let en:=set_locals bindings(dec_clock h)in evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\YfyD fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ygo en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yeha input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(ProofBatch0075.Qb1n.Yehe h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(Yehd input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yap _ _(proj1 Qgr.block_pointer_after_init)(Ygo,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycwq input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws&W&End).
exists ws;rewrite(Yap _ _(proj1 ws_pointer_after_init)(Ygo,en)(proj1 Me)eq_refl _ _ Run).
exact(conj W End).
Qed.
Theorem hash_payload_world input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start Yp7 site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\YfyD site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeW _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Yl0[seq_second]YcqW _ _ _ _ _ Yp7 h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygo,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End QbOG.
Module QbOH.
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
Import extra.
Import HostMemory.
Import QaC QcD Qjo QbFN QbNw Qf7 Qas QT QYJ QzJ Qvx Qxr QaE QeG QoN QJ QbX Qbi QaK QN Qat Qau Qct.
Open Scope N_scope.
Definition Ylc(pl bs msg:word 64)item:=forall c k,YV item c k -> (w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c.
Definition YfyE {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:=exists prior L r b len c k,Ysg s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ Ygu prior(Yq r) /\lo<=w2n(Yq r) /\ YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ List.In r L/\YV r b len/\YV item c k/\ w2n msg+176<=w2n c/\lo<w2n c+k/\~YU b len c k.
Lemma YfyF {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:Ykf s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Ylc pl bs msg item -> ~YfyE s bs pl rows n bo arr tx log buf address msg fence first lo item ->exists L,YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ Yhi bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(YfZ4 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live)as(L&Rows&Registered).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]]]]];try solve[unfold YU;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Away).
pose proof(YcI s hp _ _ _ _ Rep Base Wide b len S)as(Min&Positive&End).
assert(Early:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold YU;lia|].
destruct(Registered r I)as(Low&prior&Prev&Reg).
assert(H:w2n(Yq r)<=w2n b).
{ destruct Rep as(_&_&_&_&_&pos&next&live&slots& ((Rn&Ro&_) &Rk&_) &_).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(YU b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold YU in Bad;lia.
Qed.
Lemma YfyG {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:Yb0 s bs ws item ->sourceBase<=w2n ws ->Ya6 start ws -> (forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall kb,FLOOKUP(globals s)Yeu=Some(ValWord kb) ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp&old&fresh&warm&Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H&A&Cap&BT&TF&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Span:forall b len,Yoo ws item b len ->w2n ws<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> &_)|S];[lia|].
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(Yt3 s bs item Ready b len S);lia.
- exact(proj2(proj2(YlJ s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(YiZ s s bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+intros b len S;destruct(Span b len S);pose proof(YlI bs ltac:(lia));left;lia.
+split.
*intros b len S;destruct(Span b len S);right;lia.
*exists hp,old,fresh,warm;split.
{ exact(YrX s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base&Width&Stride&Rep) &Away).
destruct(YcI s hp _ _ _ _ Rep Base Stride c k T)as(B&Min&End).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.
Lemma YfyH {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item:Yb0 s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->Ylc pl bs msg item/\~YfyE s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,YV item b len ->w2n pl+64<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(YlJ s bs ws item Low Cache b len(or_intror Seg))as(_&_&End).
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(Yt3 s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_&_&_&_&_&c&k&_&_&_&_&_&_&Seg&Late&_).
specialize(R c k Seg);lia.
Qed.
Local Opaque evaluate Yi guestAst.
End QbOH.
Module QbOI.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWR QqW QaWQ QaS Qaa.
Import QaX0 QaP Qzz QaVN.
Open Scope N_scope.
  Definition YfyI {F}(s:state 64 F)ws bs lo hi bound kinds live child:=memory s(ws+n2w 24)%w=panSem.Word child/\ N.max(w2n ws+40)(w2n bound)<=w2n(bs:word 64) /\ Yj7 s bound lo hi kinds live/\ YDN 0(w2n ws+40)kinds live/\ YfI live child/\hi<=w2n ws.
Definition YfyJ(ws:word 64)lo hi kinds live:footprint:=fun a=>a=(ws+n2w 24)%w \/cells(Ylb kinds live)a \/cells(YLx lo hi kinds live)a.
Lemma YfyK {F}(s t:state 64 F)ws bs lo hi bound kinds live child:YfyI s ws bs lo hi bound kinds live child ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->YaK(w2n bs)(globals t) ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) -> (forall a,YfyJ ws lo hi kinds live a ->memory t a=memory s a) ->Ysk t ws bs lo hi.
Proof.
intros(Root&Fit& (Blocks&Graph&Values) &Sep&In&End)B Alloc W Keep.
refine(YcoA t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.
Import Qgh Qxs.
Lemma YfyL {F}(s:state 64 F)ws bs lo hi bound kinds live child a:YfyI s ws bs lo hi bound kinds live child ->YfyJ ws lo hi kinds live a ->w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a/\w2n a+8<=w2n bound).
Proof.
intros(_&Fit& ((Layout&_) &_) &Sep&_)Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[YcY]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply Yo;lia|right].
destruct Fields as[(node&In& [->|Edge])|(node&off&In&At&Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[YcY]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[YcY]in Layout;try contradiction.
+subst a;rewrite Yo by lia;lia.
+destruct Edge as(i&Small& ->);unfold slot_address;rewrite Yo by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=YcY(kinds node)).
{ destruct(kinds node);cbn[YTC]in At;try discriminate At;injection At as<-;cbn[YcY];lia. }
destruct Either as[->| ->];rewrite Yo by lia;lia.
Qed.
End QbOI.
Module QbOJ.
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
Import QN QT Qax QQ QaP Qad Qaa Qh5 Qeg Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qfl QZ QaT QaNI Qce Qag Qcr QaD.
Definition YfyM:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition YfyN:=Seq(Ymg(strlit "bs")80)YCp.
Definition YfyO:=DecCall(strlit "t")One(strlit "htab_new")(YHS 32 32) (Seq(Ybnr(strlit "ws")YfyM)YfyN).
Example world_cache_initializer:YcQy=Seq(Store(YRL(strlit "ws")(n2w 24))(Var Local(strlit "root")))YfyO.
Proof. reflexivity. Qed.
Theorem YfyP {F}(s t:state 64 F)ws tab ret:mapped s ->Yn s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(YfyO,s)=(Some(panSem.Return ret),t) ->exists block final base,mapped block/\YBP block ws tab base YfyM/\ Yn block base/\aligned 3 base/\w2n base<=w2n Yy/\ evaluate(YfyN,block)=(Some(panSem.Return ret),final) /\Yj t=Yj final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&Args&Look&New&Body& ->).
cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y4J entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity)eq_refl eq_refl New)as(-> &base&Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in*end.
destruct(YaE(Ybnr(strlit "ws")YfyM)YfyN st last ret eq_refl Body)as(block&Store&Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(Yap _ _ world_state_unchanged_by_tables(Yh guestFn_htab_new,entry)(proj1 M)eq_refl _ _ New);exact Ws. }
destruct(Ybns st block ws(strlit "ws")tab base 40 YfyM Name(YaT _ _ _)ltac:(reflexivity)Old Created Store)as(Layout&Gl&_).
exists block,last,base;split;[exact(YI _ st _ _ Store(YI _ entry _ _ New M))|];split;[exact Layout|split;[unfold Yn;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.
Import Qdn.
Theorem YfyQ {F}(s t:state 64 F)ws tab ret:mapped s ->Yn s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(YfyO,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\YBP t ws tab bs YfyM.
Proof.
intros M H Al Low Hi W Old Run.
destruct(YfyP s t ws tab ret M H Al Low Hi W Old Run)as(block&final&bs&Mb& ((D&Slot) &Gap&Empty) &Ptr&A&Cap&Rest&Exit).
destruct(YaE(Ymg(strlit "bs")80)YCp block final ret eq_refl Rest)as(b&Alloc&Fields).
destruct(Ytr block b _ 80 bs(proj1 Mb)Ptr Cap eq_refl Alloc)as(_&_&_&G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(Yj t)a=memory block a);rewrite Exit.
apply(YcQv(strlit "bs")80 YCp ltac:(discriminate)eq_refl Ybnn block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(Yj t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _ block_state_unchanged_by_tables(YCp,b)(proj1(YI _ _ _ _ Alloc Mb))initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(Yap _ _ world_state_unchanged_by_tables(YfyO,s)(proj1 M)eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(Yj t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold Yl in*;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite Yo by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(YPH block t bs bs tab _ _ _ Empty(N.le_refl _)Dom)].
intros off Fit;unfold Yl;apply OldWords;rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QbOJ.
Module QVx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qbr QaD QbOI QT Qag QU QaN Qfl QQ QaVg QaNM QaS QaWR QGp Qoq QaWU Qae Qar Qad QaWx QbOJ QaX1 QaWT.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfyR {F}(s:state 64 F)ws bs lo hi:=exists tab bound kinds live child,memory s(ws+n2w 32)%w=panSem.Word tab/\w2n tab+88<=w2n bs/\ w2n bound<=w2n tab/\YfyI s ws bs lo hi bound kinds live child.
Theorem state_init_places_forest_before_cache {F}(s t:state 64 F) (ws fp sp db hash descriptors:word 64)n lo hi ret:mapped s ->YaI s ws fp sp ->YbA ws fp sp ->Yqx s db descriptors n lo hi ->w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\YfyR t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(Ycmm s t ws db hash descriptors n lo hi ret M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)as(en&decoded&value&post&closed&_&DB&H&Owned&Decode&Map&Frame&Room&Ws&DbCell&LocalRoot&MapPost&Mem&G&Finish&FinalMem&FinalG).
set(base:=Yab ws(n2w 40))in*.
destruct(Frame fp sp Arena Order)as(Old&Ord).
destruct(Yco7 en decoded base fp sp db hash descriptors n lo hi value Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)as(bound&kinds&live&root& -> &Alloc&Forest&Sep&In).
assert(W:YaK(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YcR7 en decoded base fp sp _ Map Old Ord Decode)as(top&Ptr&Grow&Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaK(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed&Check).
rewrite(Yap _ _ Closed(Yh guestFn_decode_witness_to_mpt,en) (proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:Yj7 post bound lo hi kinds live)by(unfold Yj7;rewrite Mem;exact Forest).
destruct(Ycmg post closed bound ws root(w2n base)lo hi kinds live ret MapPost A W Where Post Room Graph Sep Finish)as(Stored&FinalForest&Keeps).
assert(Floor:YaK(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h&Heap&WH&Limit);destruct A as(h' &OldHeap&Bound&_).
rewrite Heap in OldHeap;injection OldHeap as<-.
exists h;split;[exact Heap|lia]. }
destruct(YcoC post closed _ ret MapPost Floor Finish)as(bs&Bs&Older&Backed).
destruct(Yv0 _ YcRM(Yh guestFn_decode_witness_to_mpt)eq_refl en decoded _ Map(ex_intro _ _(ex_intro _ fp(ex_intro _ sp(conj Old Ord))))Decode Logic.I)as(tab&f&p&AP&O).
destruct O as(TabLow&TabMax&_&_&_&Al&_).
destruct Floor as(front&HTab&Fit&_);rewrite G,(proj1 AP)in HTab;injection HTab as<-.
rewrite world_cache_initializer in Finish.
destruct(YaE(Store(YRL(strlit "ws")(n2w 24))(Var Local(strlit "root")))YfyO post closed ret eq_refl Finish)as(store&First&Rest).
destruct(Ybm _ _ _ _ First)as(_&Gl).
destruct(YfyQ store closed ws tab ret(YI _ _ _ _ First MapPost)ltac:(unfold Yn;rewrite Gl,G;exact(proj1 AP))Al TabLow TabMax ltac:(rewrite Gl;exact Where)ltac:(lia)Rest)as(block&B&_& (_&Slot) &Gap&_).
rewrite Bs in B;injection B as<-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold Yj7;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End QVx.
Module QbOK.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QVx Qdb QUA QT QU QaY QQ QaVg QgN QN Qae QaA Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Theorem setup_cache_bound {F}(s t:state 64 F) (hp db descriptors:word 64)n lo hi:mapped s ->YZ s ->Yn s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->Yqx s db descriptors n lo hi ->evaluate(discard "state_init"YFS,s)=(None,t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\YfyR t hp bs lo hi.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbM _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
pose proof Args as ActualArgs.
cbn[YFS extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(Yj8(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(Yg4 _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(state_init_places_forest_before_cache entry u hp fp sp db hash descriptors n lo hi val M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End QbOK.
Module QbOL.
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
Import QVx QbOK QaX0 QZ QU QaNH QaNG Qbe Qaa Qbg QaY QQ QaWC Qhe QJ QgN QaWB QN QaW8 QaW5 QaX3 QaN9 Qae QaVP Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:YrB s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Theorem setup_places_cache_after_forest {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high p:mapped s ->YrB s high st pad out ->Ya s(strlit "si")si ->Yl s si 40=panSem.Word descriptors ->Yl s si 48=panSem.Word(n2w n) ->Yl s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YGA s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcQf(strlit "nodedb"))s p u ->Yea p=true ->exists finish ws bs,reached YcRO finish p u/\code finish=Yi/\ FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\YfyR finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(YclY s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcQs s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Frame;[exact Code| |];rewrite Yo by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(YclZ b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcQr b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaT. }
rewrite state_setup_shape in R2.
destruct(YclJ(discard "state_init"YFS)YcRO z p u eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(setup_cache_bound z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs&Bs&Bound).
destruct(YcoE z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&_&_&_&_&_&_&block&Forest&_).
destruct(YcoB finish hp block lo hi Forest)as(_&_&_&_&Ws&_).
exists finish,hp,bs;exact(conj Rest(conj(proj1(YI _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End QbOL.
Module QbOM.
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
Import QVx QbOL QZ QaNG QaVG Qan Qaa Qah Qa7 Qbg Qbp QaVi QQ QJ QN QaW7 QaVo QaVp QaW9 Qao9 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem initialized_cache_placement input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH u ->exists ws bs lo hi,88<=lo/\ FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\YfyR u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yea YeH=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(YciR HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydsk input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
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
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Yckc b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(setup_places_cache_after_forest db u si arr Yc1 Yc0 out count m lo(w2n si) (w2n fin)YeH Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(finish&ws&bs&Route&Code&Bs&Ws&Bound).
pose proof(YclU finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End QbOM.
Module Qhc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QVx QbOI QbOM Qcx Qah QgD QeE QaX QQ Qac QaZ6 QJ Qaj QaWR QcZ QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition Ych {F}(s:state 64 F)ws bs:=exists lo hi,88<=lo/\YfyR s ws bs lo hi.
Theorem header_cache_placement input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->Ych h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(Ygp _(@YhH _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(initialized_cache_placement input ctxt s0 k st D Origin)as(w&b&lo&hi&Low&Name&Ptr&Bound).
rewrite W in Ptr;injection Ptr as<-;rewrite B in Name;injection Name as<-.
exists lo,hi;split;[exact Low|].
unfold YfyR,YfyI,QaWR.Yj7 in*;rewrite Mem;exact Bound.
Qed.
End Qhc.
Module QDp.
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
Import extra.
Import HostMemory.
Import Qjo QbNw Qas QZ QT QYJ QzJ Qvx QaG QaE Qgo Qos QJ QbX QaK Qau Qct QbOH Qhc.
Open Scope N_scope.
  Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Ya6 start ws/\w2n pl+64<=w2n ws/\ Ych s ws bs/\Ylc pl bs msg item/\ YbS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yhi bs pl bo tx log msg fence L item/\ YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L.
Definition YfyS {F}(s:state 64 F)bs tx(pl:word 64) :=forall ev,YF s ev ->exists cm target,w2n pl<=w2n cm/\w2n cm+40<=scratchStart/\ Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ (w2n target+20<=w2n bs \/Yem s bs tx target).
Lemma YfyT {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:Yb0 s bs ws item ->Ya6 start ws ->Ych s ws bs ->w2n pl+64<=w2n ws ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ykf s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(YfyH s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc&No).
destruct(YfyF s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L&Rows&Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(YfyG start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)Yeu=Some(ValWord q))in E;rewrite K in E;injection E as<-;lia.
Qed.
End QDp.
Module Qro.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvx QdJ Qb8R QDp Qas Qgo Qdf QaT Qkh.
Open Scope N_scope.
Definition Ygm {F}(s:state 64 F)tx:Prop:=Ygy s tx(Build_record_table 24 52 56 32) /\ Ygy s tx(Build_record_table 56 20 24 8).
Lemma Y6F {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L ->Yd7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yb8 s tx ->Ygm s tx ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior& (rn&Count&_& (hp&outer&registry&_&_&_&Dir&_) &_&_&Hist&_) &_) (Tables&Cache&Ix)Order(Storage&Created).
destruct Dir as(_& (_&Field) &_&_&Heap&_&Log&_& (Outer&_) &_).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc&codeRow&Hc& (_&Code) &LinkedCode&_).
destruct(proj1 Ix)as(ha&readRow&Ha& (_&Read) &LinkedRead&_).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with|-Ygy _ _(Build_record_table ?off _ _ _)=>destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row&Cell&Live&_);exists hp,row;exact(conj Heap(conj Cell Live))end.
Qed.
Lemma YfyU {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ysd msg tx s ->Ygm s tx ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Ix(_&Order)Links.
exact(Y6F s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End Qro.
Module QbON.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgS QyV QZ QT QU Qao QaG QaM QQ QRk Qbm QoC QN Qe8 Qc2 QiF QCI Qak Qn8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YfyV(ev a:word 64):Prop:=a<>(ev+n2w 16)%w/\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Lemma YfyW {F}(s t:state 64 F)key f args ev cost:YsM f=Some cost ->mapped s ->YH ev ->YF s ev ->YyC s t key f args ->YF t ev/\forall a,YfyV ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold YsM in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as<-.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yl en ev 16)as[sp]eqn:S.
assert(R:eval en(YgZ 16)=Some(ValWord sp))by(apply(Ye4 en ev 16 sp Ev);[apply(Ycn en ev 16 M Fm);lia|exact S]).
destruct(YFR en z ev sp rv Ev R Run)as(G&_&Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(Diff&_);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as<-|discriminate Check].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxl(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(_&Out);apply Mem;lia.
Qed.
Fixpoint paid_chain(n:nat)(p:prog 64):option(prog 64):=match n,p with|O,_=>Some p|S k,DecCall _ _ name _ q=>match YsM name with|Some _=>paid_chain k q|None=>None end|_,_=>None end.
Lemma YfyX {F} ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->caller_path Yb5 tgt u p s ->mapped s ->YH ev ->YF s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path Yb5 tgt u tail z/\mapped z/\YF z ev/\ (forall a,YfyV ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(YsM f)as[cost|]eqn:Price;[|discriminate Cut];destruct(Yb5Y _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:YyC s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(YfyW s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdEG name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdEF name bound key f)Cut Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
End QbON.
Module Q3q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbc Qey QAD QZ QT QU QZO QEZ QFE QDc QaB QeL QJ Qab Qaj QN QnA.
Open Scope N_scope.
Definition YVv:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").
Lemma YfyY {F}(s:state 64 F)args vs p ls rt: (List.nth_error args 3=Some YVv \/List.nth_error args 3=Some to_target) ->List.nth_error args 4=Some to_target ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\ FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\ Ya s(strlit "to")recipient/\ (sender=recipient \/forall msg,Ya s(strlit "msg")msg ->Yl s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdE2 in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qey.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &To).
split;[exact To|].
destruct Third as[At|At];destruct(Qey.mmap_nth _ _ _ _ _ Eval At)as(sv& [= <-] &From).
- right;intros msg M.
unfold YVv in From;cbn[eval]in From;rewrite(Ybg _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.
Lemma YfyZ {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcU s last k/\ (forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yfya {F} root(start s t:state 64 F)k sh a q:code s=Yi ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->exists en last,reached root start q en/\Yx en=Yx s/\code en=Yi/\evaluate(q,en)=(None,last) /\t=YcU s last k/\ (forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(YfyZ _ _ _ _ _ _ _ Run)as(en&last&Child&Rq& -> &Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yx en=Yx s/\code en=Yi).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YAn s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz&Gz).
split;[transitivity(Yx u);[reflexivity|unfold Yx;rewrite Mz,Gz;reflexivity] |transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.
Definition YFD {F}(u en:state 64 F):Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ Ya u(strlit "to")recipient/\ (sender=recipient \/forall msg,Ya u(strlit "msg")msg ->Yl u msg 32=panSem.Word sender).
Definition Yfyb(pay:prog 64):Prop:=pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\ dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\ dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\ dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\ dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).
Lemma Yfyc {F} pay root(start u m:state 64 F): (pay=cc_pay \/pay=YvP) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFD u en.
Proof.
intros Pay C R Run.
assert(Sh:Yfyb pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yfya _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yfya _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(Yfya _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(Yfya _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(Ydgz _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply YapC in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVv \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YfyY _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !YfXb by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Q3q.
Module QbOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbON Q3q QyV QZ Q6Y QT QU QlD Qaa Qao QaG Qfo QaM QQ Qjy Qbm QN Qc2 QiF QCI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition after_message op:=match Ypv op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.
Lemma paid_scan op:(op=241 \/op=242) ->paid_chain 8(Yh(Yax op))=Some(Ypv op) /\ scanned_to(Yhu op)8(Yh(Yax op))false=true/\ Ypv op=Dec(strlit "msg")One(YgZ 112)(after_message op) /\ spine_keeps(strlit "msg")Yb5(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.
Lemma Yfyd:spine_keeps(strlit "to")Yb5(after_message 241)=true/\ after_message 242=Dec(strlit "to")One YVv(after_target 242) /\ spine_keeps(strlit "to")Yb5(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfye ev:YH ev ->YfyV ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia.
- left;rewrite Yo by lia;lia.
Qed.
Definition Yfyf {F}(h u:state 64 F)ev:Prop:=exists pm to,Yl h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\ Ya u(strlit "to")to/\ (to=(ev+n2w 240)%w \/(YfyV ev(pm+n2w 32)%w ->Yl h pm 32=panSem.Word to)).
Theorem Yfyg {F}(h u:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb5 tgt u(Yh(Yax op))h ->Yfyf h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut&Scan&Sh&KeepMsg).
destruct(YfyX ev(Yhu op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YWJ _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yl h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yl z ev 112=panSem.Word pm)by(unfold Yl;rewrite Keep by exact(Yfye ev Fr);exact Ptr).
rewrite(Ye4 z ev 112 pm Ez(Ycn z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(Yeja _ _ _ _ _ _ Rest KeepMsg);apply YfQB).
destruct Yfyd as(KeepCall&Code&KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(Yeja _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YWJ _ _ _ _ _ _ _ _ Rest eq_refl)as(rv&ReadTo&Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in*.
assert(Key:Ya x(strlit "msg")pm)by apply YfQB.
unfold YVv in ReadTo;cbn[eval]in ReadTo;rewrite(Ybg _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as<-.
destruct(Yl z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+unfold Ya;rewrite(Yeja _ _ _ _ _ _ Tail KeepCode),YfQB.
change(Some(Val(Yl z pm 32))=Some(ValWord to));now rewrite At.
+intro Safe;unfold Yl in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbOO.
Module Qdw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsE Qbg QJ QT QdC.
Open Scope N_scope.
Local Opaque evaluate.
Example prologue_requires_initialization:Yfu Yea ProofBatch0087.QsE.Y3S ProofBatch0087.QsE.Yfi0 prologue=false.
Proof. vm_compute;reflexivity. Qed.
End Qdw.
Module QHM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ Qdw Qf7 Qez QZ QT Qag QcQ QU Qaw QcF Qao Qbj QaW QaG Qah Q96 Qa7 Qm2 QaE QwL Qcg Qbg QQ QbM Qa9 Qn9 Qac Qai Qbm Qdh QdK Qjz QdC Q5M Qyt Qzv Qaf Qaq QsE QJ QY QN Qdf QG Qay Qby QTp.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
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
  Definition Yfyh {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybu en bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Yl en msg 16=panSem.Word sender/\Yl en msg 32=panSem.Word recipient/\ YcG bs sender/\YcG bs recipient.
Theorem Yfyi input ctxt s0 k lower en r fin ev msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Yfyh en msg ->forall a,scratchStart<=w2n a ->Yeq(w2n a)(globals en) ->YxF en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Live&Journal&From&To&SR&RR)a High Cursor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFw input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YzB start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlI;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y2n en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycn en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yef en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YUK move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(Yftx input ctxt s0 k en u y rv a lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
exact(proj2(Yftv input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)High Witness)).
Qed.
End QHM.
Module QbOP.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qau QzJ Qxr Qw9 Qbe QaL Qng QZ.
  Definition Yfyj {F}(s:state 64 F)log address p:Prop:= (exists nodes next i width,Yao s address 40 nodes/\Yao s address 64 next/\ Yao s address 0 width/\0<w2n i<w2n next/\YfQ s nodes i 24(width*n2w 8)%w/\YfQ s nodes i 8 p) \/ (exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count/\ (Yl s(YhD log i)0=Word p \/ (Yl s(YhD log i)0=Word address/\Yl s(YhD log i)16<>Word(n2w 0) /\ Yl s(YhD log i)24=Word p))).
Lemma Yfyk(all:list table_instance)(P:word 64->Prop):exists selected,forall r,List.In r selected<->List.In r all/\P(Yq r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(P(Yq a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Lemma Yfyl(rows:list table_instance)(P:word 64->Prop):exists small,(forall r,List.In r small ->List.In r rows) /\ forall p,Ygu small p<->Ygu rows p/\P p.
Proof.
destruct(Yfyk rows P)as(xs&Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q&I&E&W);apply Spec in I as(J&K);split;[exists q;auto|now rewrite<-E].
- intros((q&I&E&W) &K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.
Theorem Yfym {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->exists small,Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\ forall p,Ygu small p<->Ygu prior p/\Yfyj s log address p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
destruct(Yfyl registry(Yfyj s log address))as(small&Sub&Spec).
assert(S:forall p,Ygu small p<->Ygu prior p/\Yfyj s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_&_&_&_&_&_&_&_&pos&nxt&live&slots& (_&_&_&_&_&Width&_) &_) &_).
rewrite<-A;exists nodes,next,i,(n2w(Yau outer));auto 9.
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite<-A;auto]].
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbOP.
Module QbOQ.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qau QzJ Qxr QbOP Qcy.
  Theorem Yfyn {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->exists small,Ysg s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\ forall p,Ygu small p<->Ygu prior p/\Ygu other p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
intros(rn2&L2&N2&_& (hp2&outer2&registry2&Eq2&_&A2&Tx2&Ret2&_) &Hist2&_).
rewrite N in N2;injection N2 as<-.
destruct Tx2 as(_&_&_&_&_&_&_&_& (Tr2&_) &nodes2&next2&Ns2&Nx2&Term2).
pose proof Tx as(_&_&_&_&_&_&_&_& (Tr1&_) &_).
destruct(Ya9 s hp hp2 outer outer2(proj1 Tr1) (proj1 Tr2)ltac:(congruence)).
destruct(Yfyl registry(Ygu other))as(small&Sub&Spec).
assert(S:forall p,Ygu small p<->Ygu prior p/\Ygu other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as<-.
rewrite Nx in Nx2;injection Nx2 as<-.
apply(proj1(Eq2 p));exact(Term2 i p I Tag Val).
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q&Q&Reg2).
rewrite P in Q;injection Q as<-;apply Eq2;exact Reg2.
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q&k2&v2&T2&_&_&Known2).
rewrite T in T2;injection T2 as<-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbOQ.
Module QbOR.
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
Import QT QN QZ Qao QQ Qap Qaz Qbb Qa2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbZ Qaa Q8n Qgb Qae QBm Qbs.
Import alignment.
Import QqO.
Import QSy Q7t Qoa QJ QT8 QR7 QUm Qake Q8n QUD QaP Qau Qjh QbE9 QbEA Qb8j Qb2 Q2P QzT Qas QbU QnO QdJ Qw1.
Definition Yfyo {F}(s:state 64 F)ev(fence:word 64):=Yl s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(Yl s ev 144)).
Lemma Yfyp {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpF,s)=(None,t) ->Yfyo s ev fence -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ Yfyo t ev fence.
Proof.
intros M Fr(Stack&Ix)Valid Run Floor;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YB5 s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_&_&FM&MF&FH&_).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Yq3;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(YdfF s t ev(proj1 M)Ev Len Run)]]].
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YUH s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YdeM s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&Dst&_&_&Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros[];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+destruct(YdfD _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2&old2&fresh2&warm2&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(Ptr2&_&Hi2&_).
unfold Yn in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YaB YE YpF s)as(k&W).
destruct(YdeE s t ev dst cap len k(proj1 M)Ev Len Cap(YUH s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_&Keys&_&Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold Yl;rewrite Keep.
*unfold Yl in Dst;rewrite Dst;exact Lower.
*right;change(w2n hp<=scratchStart)in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.
Import QaC.
Theorem Yfyq {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpF,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo s ev fence ->G s ->G t/\Yfyo t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old).
destruct(Yfyp s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfRf s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfRh s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yn in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(Yf11 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm M Inv(proj1 Lay)Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
*apply(Yih s t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Early;rewrite Yo by lia;lia.
+intros a E;rewrite<- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite Yo by lia;lia.
Qed.
Import QLm QuO QzF Qbn QC5 Qyh.
Theorem Yfyr {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=YBc \/p=YuW) ->mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo s ev fence ->G s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(Yfyq head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAl p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YbN(Yag true)_(YbK _ 8)(YAl p)ltac:(destruct Q as[->| ->];vm_compute;reflexivity)u t _(proj1 Mu)Push).
Qed.
End QbOR.
Module QbOS.
Import QaC.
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
Import QT QN QU QZ Qao QaG QQ Qap Qaz Qbb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbZ Qaa Qgb QBm Qbs.
Import alignment.
Import QqO.
Import Qoa QJ QR7 QbE QaP Qau Q2P QzT Qas QbU.
Import Qos QUX QbOR Qb8e QuO QzF Qjm Qb0 QVc QC5 QcN.
Theorem Yfys {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yzp u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo u parent fence ->G u ->evaluate(Ykj,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydf1 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf64 a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yfyo c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNF a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold Yfyo;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf0f head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Yox s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf0g head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(Yfyr head c t YBc parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End QbOS.
Module QbOT.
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
Import QN QU Qao QQ QJ Qaa QaG QaP Qcs QuO Qb0 Qos QqO QbE Qa2 Qyh QSd Qb9 QbA QbOS QzT QAc QsB Qb2 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yfyt {F}(head s u t:state 64 F)child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->evaluate(Ykj,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(Yfys head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint Ch Fr Low Gap Parent M Name Active Buf(YdfH u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfyu(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->YxU s scratchStart hi ->evaluate(Ytj,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yde9 s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply Yv2;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfyv(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(YjE,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply Yv2;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.
Import QsL QK6 Qmo QcG QBm QzF QBx Qag Qck QaG QbOR QC5 QtH Q8T QZ.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma Yfyw root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->hi+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart hi)) ->evaluate(YjG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxU u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Ykj u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlU u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yfyu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yfyx root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH ev ->YF s ev ->hi+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yfyw root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yfyv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
  Theorem Yfyy root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo u ->hi+32<dimword 64 -> (forall p v,(p=Ykj \/p=YlU) ->reached root start p u ->evaluate(p,u)=(None,v) ->YxU v scratchStart hi) -> (forall c,reached root start Ydm u ->evaluate(Ydm,u)=(None,c) ->Good c/\Yex c parent previous bs pl rows n bo arr tx log builder msg fence first/\ parent_fields u c parent) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(Yfyx root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(Yfyt head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold YlU in Arm,Site.
destruct(Yqv Ydm YuW _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(Merge c(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yl c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YBp;cbn;tauto).
unfold Yl;rewrite Mem;exact(proj1 SO). }
exact(Yfyr head c v YuW parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_intror eq_refl) (YI _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK).
Qed.
End Dispatch.
End QbOT.
Module QbOU.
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
Import QN QT QQ QaT QU Qaa QZ QqO QaG QeG QaP Qao QUD QbAB QbAC QPy Qmo Q8T QbAL Q8U QB6 QRo Qa2 Qb8j Qb2 QzT Qas QnO QdJ Qw1 QtH.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Yfyz bs tx msg items parent(fence:word 64):footprint:=fun a=>Yf6f bs tx msg items parent a \/w2n a+8<=w2n fence.
Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)Ydm) [strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfz0 {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yex s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s -> (forall hp old fresh warm,YYq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl s parent P/\YvD s P) ->evaluate(Ydm,s)=(None,t) ->G t/\Yex t parent previous bs pl rows n bo arr tx log builder msg fence first/\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E.
destruct(YB5 s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf6W s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf6Y s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=Yfyz bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf6g s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YB9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf72 s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf6X bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YBp ->Yl t parent i=Yl s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf6S s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbN _ _(YbK _ 12)_((proj1(forallb_forall _ _))success_builder_keys _ I)s t _(proj1 M)E). }
assert(New:YYq t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(YdeZ s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+eapply(Yf11 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
*split.
-- apply(Yr2 s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(Yih s t tx Fields0);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Early;rewrite Yo by lia;lia.
*intros a D;rewrite<- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&stackTop&Facts).
split;[unfold YF;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.
Import QbOT QuO QJ Qos Qb0 QbE QAc QaP QsL QSd QzF.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yfz1 root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo u ->hi+32<dimword 64 -> (forall p v,(p=Ykj \/p=YlU) ->reached root start p u ->evaluate(p,u)=(None,v) ->YxU v scratchStart hi) ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl u parent P/\YvD u P) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(Yfyy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range(fun c _ Succ=>Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)Flow Run).
Qed.
End Dispatch.
End QbOU.
Module Q97.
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
Import QN QQ QU Qaa QZ QqO QeG Qao QUD Q8T QB6 QRo.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbAg Q3Z QwD Q4E QgC QbAW QbAT QbAO QX4 Q8K QIr QbAS QbAR QeG Qba QbOU Qbu Qac QeC Qma QD7 Q4D QfC.
Definition Yvl {F}(u:state 64 F)parent(fence:word 64):=forall l data,Yl u parent 88=panSem.Word l ->Yl u l 0=panSem.Word data ->w2n fence<=w2n data.
Theorem Yfz2 {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall Extra P:word 64 ->Prop, (forall a,P a ->Yfyz bs tx msg((old++fresh)++warm)parent fence a \/Extra a) -> (forall a,Extra a ->w2n a+8<=w2n hp) -> (forall l data cap,Yl u parent 88=panSem.Word l ->Yl u l 0=panSem.Word data ->Yl u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) -> (forall b len,YeO u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->Yjl u parent P/\YvD u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr&_&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i&J& ->)|Span].
- rewrite Yo in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i&J& ->)|Span];[rewrite Yo in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(Yf8F u parent previous(Yfi u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yl in Htab;now rewrite Htab).
set(Q:=fun a=>YiJ bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a[A|[A|A]];[exact(Yt4 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i&J& ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold YBp in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,Ynq u tab keys nodes ord cap size stride ->forall ns,Yl u tab 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Q a ->YNA u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a[A|A].
- exact(YfGj u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(Yf91 u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:YeO u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns&Rt&Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:QbAW.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf87 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf88 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQd u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(Yf7y u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7t u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:Ynq en tab keys nodes ord cap size stride).
{ refine(YVc u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->Yl en tab i=Yl u tab i).
{ destruct Order as(_&_&_&_&Top).
intros i Off;unfold Yl;rewrite Mem2;apply Keep;left;rewrite Yo by(pose proof(w2n_lt parent);lia);lia. }
apply(Yf7E en tab _ _ Incl).
refine(Yf7I en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+intros a A;specialize(Below a A);lia.
+refine(Yf7X en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
*intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
*intros x Hit a A;specialize(Below a A).
refine(Yf7a en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(Yf7b en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.
Theorem Y9B {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl u parent P/\YvD u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(Yfz2 u child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L(fun _=>False)P _ _ _ _).
- intros a A;now left.
- intros a[].
- intros l d c S D K Sm H a[].
- intros b len Seg a[].
Qed.
End Q97.
Module QJD.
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
Import QN Qaa QZ Qao Q8T.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QX4 QeC QfC Q97 QaQ Qau Qcy Qbh Qgi Q8U QaK.
Lemma Y3z {F}(s t:state 64 F)hp top base specs xs ys:memory t=memory s ->List.Forall2(YaV s base)specs xs ->List.Forall2(YaV t base)specs ys -> (forall r,List.In r xs ->Ybi s hp r) ->(forall r,List.In r ys ->Ybi t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:YaV t base spec ?peer|-_=>assert(E:r=peer)by(assert(A:Yq r=Yq peer)by(destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yl in A,B;rewrite Mem in B;congruence);rewrite<-(Yrq s hp r(Rx r(or_introl eq_refl))), <-(Yrq t top peer(Ry peer(or_introl eq_refl))),A;unfold YC6,YP0,Yl;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Definition Ykq {F}(s:state 64 F)bs tx msg fence first parent:=forall l data cap,Yl s parent 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->w2n msg+176<=w2n data/\exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap).
Lemma Yfz3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:YH parent ->YcF s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->Ykq s bs tx msg fence first parent ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first/\Yvl s parent fence.
Proof.
intros Fr(tab&keys&nodes&ord&max&size&stride&_&_&_& (l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot(proj1 Vec) (proj2(proj2 Vec))Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as<-;rewrite(proj1 Vec)in D;injection D as<-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold Yl;rewrite Mem;exact Slot|split;[unfold Yfa,Yl;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(Yf6g u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i&J& ->)|Span].
- rewrite Yo in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above&owns&Rt&O).
destruct(YfGi s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3z u s hp h bs _ _ _(eq_sym Mem)L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3z u s hp h tx _ _ _(eq_sym Mem)L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3z u s hp h msg _ _ _(eq_sym Mem)L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf&Roof&_).
destruct A as[[Read|(i&J& ->)]| ->].
+specialize(Apart a Read);lia.
+assert(i<=232)by(unfold YBp in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yo in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yo in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QJD.
Module QbOV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QT.
Open Scope N_scope.
Import Qae.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qng QaE QzJ QeG QaC QaK Qvx Qbi QP6 Qv8 Qad.
Theorem Yfz4 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YiJ bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->Ykf t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_&_&_&_&TxF&_).
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrX s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left))Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r&b&len&I&Sg&C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(Yf2P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a[A B];apply Keep;right;lia.
- intros a[A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr&Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzk t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzk t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzk t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbOV.
Module QbOW.
Import Qac.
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
Import QN QT QQ QU Qaa QaG QeG QaP Qao QbAC QPy Qmo QbAL QB6 QRo Qa2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvx QbOV Qnl Qab Qae QzJ QaE QJ.
Definition merge_protected bs tx msg items(parent fence:word 64):footprint:=fun a=>(YiJ bs tx msg items a \/w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.
Theorem Yfz5 {F}(caller s t:state 64 F)child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in mapped caller ->Yj s=Yj caller ->reached Ydm caller(Yh guestFn_incorporate_child_on_success)s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->w2n log+YP<=w2n tx ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yjl s parent R ->YvD caller R ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->Ykf t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr&Al&Limit&Bs&Tx&FM&MF&FH&_).
pose proof Live as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,YiJ bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a[[[A B]|[[A B]|[[A B]|(r&b&len&I&Sg&A&B)]]]|C];try lia.
pose proof(YQ5 s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B| ->];[left;now apply Low|right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->YB9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal(@globals 64 F)Same).
assert(Evc:YF caller parent)by(unfold YF;now rewrite<-Gl).
assert(Pc:Yn caller hp)by(unfold Yn;now rewrite<-Gl).
pose proof(Yf71 caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band(or_intror eq_refl)Away Own Union E)as All.
destruct(Yf6V(Yh guestFn_incorporate_child_on_success)s t hp _ ltac:(vm_compute;reflexivity)Ms Ptr Al Limit E Logic.I)as(top&Pt&At&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byt&_).
refine(Yfz4 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L Live Lay Pt At Span After Dom Byt _(fun a B=>All a(or_introl B))).
intros k I;exact(YbN k _(YbK k 12)(Yh guestFn_incorporate_child_on_success)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 Ms)E).
Qed.
End QbOW.
Module QmN.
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
Import QN QQ QU QZ QqO QeG Qao QUD QB6 QRo.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QeG QeC Qma QfC Q97 QJD Qvx QbOW Qau Qat Qnl Qgi Qab Qae.
  Definition YcH {F}(x:state 64 F)parent b len:=YeO x parent b len \/exists l cap,Yl x parent 88=panSem.Word l/\Yl x l 0=panSem.Word b/\ Yl x l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n b<scratchStart/\len=8*cap.
Theorem Yfz6 {F}(x s:state 64 F)child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:mapped x ->Yj s=Yj x ->YH parent ->w2n child+280<=w2n parent ->Ya x(strlit "child")child ->Yex x parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx x bs tx msg fence first[(parent,previous)] ->YcF x parent previous ->Ykq x bs tx msg fence first parent ->YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yav(YcH x parent)r) ->exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in Yjl s parent R/\YvD x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs(prior& (rn&_&_&_&_&_&_&Ext&_) &_)Apart.
destruct(YB5 x _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(Yfz3 x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia)Logs)as(Own&Floor).
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal(@globals 64 F)Same).
assert(New:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrX x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm(proj1 Lay)_ Al(conj(N.le_refl _)Limit)_ _(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_).
- unfold Yn;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L/\YV r b len/\YC b len a).
assert(Clear:forall b len,YcH x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r&c&k&J&Sg&A&B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence).
enough(Both:Yjl x parent R/\YvD x R).
{ split;[unfold Yjl,Yfa,Yl;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(Yfz2 x child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]C(or_introl eq_refl)Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a[[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r&b&len&J&Sg&A)]]].
+left;left;left;left;now left.
+left;left;left;left;right;now left.
+left;left;left;left;right;right;now left.
+apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r&b&len&J&Sg&A&B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(YQ5 s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End QmN.
Module QbOX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QZ Qaa Qao QfC Qbd QwD QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Import QaG.
Definition Yfz7 {F}(s:state 64 F):Prop:=forall ev,YF s ev ->forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16<>panSem.Word(n2w 1).
Lemma Yfz8 {F}(a out:state 64 F)ev rec:YF a ev ->(forall e,YF out e ->e=ev) ->Yfz7 a ->YH ev ->YcF a ev rec -> (forall x,Yev a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->Yfz7 out.
Proof.
intros Active Unique Big(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yo;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold Yl in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yl in Slot;rewrite Slot in P;injection P as<-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End QbOX.
Module QTs.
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
Import QaA Qak QQ Qdm Qgy QaX QG.
Import SourceSemantics.
Import QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbp Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV QdW QeW Qab QdG QaA.
  Definition Yx1 {F}args(b en:state 64 F):=exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs/\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma Yfz9 {F}args(b e1 e2:state 64 F):Yx1 args b e1 ->Yx1 args b e2 ->e1=e2.
Proof. intros(v1&b1&l1&r1&A1&L1& ->)(v2&b2&l2&r2&A2&L2& ->);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;reflexivity. Qed.
Theorem YfzA {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yj en=Yj b/\Yx1 args b en/\(en=sys \/Y3b args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(Yctp(set_locals ls(dec_clock t))sys(proj1 M)Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkA _ _ _ _ Run)]].
+split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.
Import QdW Qb8.
  End QTs.
Module QcI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaa Qa6 QDC Qhw Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QDb.
Import panSem.
Import QQT Qbu Qbz Qao Qaa Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qaa Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT Qao Qa3 Qoa Qa6 Qbu Qaa QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import QkL QDb QbE.
Open Scope N_scope.
  Fixpoint parked_buffers(m:QQT.YEE)(upper:word 64)(fs:list(word 64*word 64)):bool:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>let mark:=Y8 m rc 56 in(scratchStart<=?w2n(Y8 m p 24)) && (w2n(Y8 m p 32)<=?w2n(Y8 m p 40)) && (w2n(Y8 m p 24)+w2n(Y8 m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&parked_buffers m mark rest|[]=>true end|[]=>true end.
Lemma YfzB m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E)Le;repeat split;try assumption;lia.
Qed.
  Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a|[]=>False end|[]=>False end.
Lemma YfzC(m m':QQT.YEE)u fs: (forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold Y8 in*;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H&Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.
  Lemma YfzD m u c rc p rp rest:parked_buffers m u((c,rc)::(p,rp)::rest)=true ->let mark:=Y8 m rc 56 in scratchStart<=w2n(Y8 m p 24) /\w2n(Y8 m p 32)<=w2n(Y8 m p 40) /\ w2n(Y8 m p 24)+w2n(Y8 m p 40)<=w2n mark/\w2n mark<=w2n u/\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E);auto.
Qed.
  Definition YbZ {F}(start s:state 64 F):=exists ev rec tail root stack,YaC s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true/\ Yae s ev/\ exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.
Lemma YfzE {F}(start s:state 64 F):YbZ start s ->YVa start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&B&_);exists ev,rec,tail,root,stack;auto. Qed.
  Lemma YfzF {F}(s:state 64 F)fp c rc p rp rest:FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->Yae s p.
Proof.
intros Fp Chk;destruct(YfzD _ _ _ _ _ _ _ Chk)as(A&B&C&D&_).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.
  Lemma YfzG {F}(s t:state 64 F)fp c rc p rp rest:parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory s)rc 56)) -> (forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->Yae t p/\ exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(YfzD _ _ _ _ _ _ _ Chk)as(A&B&C&D&E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->Y8(memory t)p i=Y8(memory s)p i).
{ intros i I;unfold Y8;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(Y8(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(Y8(memory s)rc 56);split;[exact Fp|].
apply(YfzC(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.
    Import QG5.
Import Q4M QT Qa6 Qao Qaa.
Import ProtectedGlobal Qab.
Import QPr QD7.
Import ffi.
Import Qzk QT.
Import FrameIterationWork Qex.
Import QvO QJ.
Import ProtectedGlobal.
Import Qaa Qab QaH QPr QnJ QD7 Qbu QaP Qa6 QDC Qwi Qbz Qa3 Qkt Qa4 Qsf Qhw Qgz Qub.
Lemma YfzH fs a:parked_buffer_cells fs a -> (exists c rc,List.In(c,rc)fs/\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' &rc' &I&E)|(p' &r' &i&I&Ii&E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.
  Lemma YfzI root stack ev rec tail a:nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->YOJ ev rec a.
Proof.
intros N C;destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\w2n r+104<=w2n p/\w2n p+280<=2965299200).
{ intros p r I;destruct(Ymd _ _ _ _ _ N p r I)as(Hr&Fp).
pose proof Fp as(_&Rp&_);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as<- <-;destruct(YaL _ _ _ Old)as((_&Pg&_) &_);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply Yo;exact B).
destruct(YfzH _ _ C)as[(c&rc& [E|I] & ->)|(p&r&i&I&Ii& ->)].
- injection E as<- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.
  Lemma YfzJ {F}(s t:state 64 F)root stack ev rec tail u u':nested_frames root stack((ev,rec)::tail) ->Yei s t ev rec ->w2n u<=w2n u' ->parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(YfzB _ u);[|exact Le].
apply(YfzC(memory s));[|exact Chk].
intros a A;exact(Obs a(YfzI root stack ev rec tail a N A)).
Qed.
End QcI.
Module QmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa Qaz Qap Qa6 QDC Qhw Qub Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qb6 Qar Qa4.
Import SourceSemantics.
Import QJg QDb Qb1.
Import panSem.
Import Qbz Qar Qao Qaa Qa3 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QQ QdL.
Import asm.
Import Qqo Qap Qaz Qa6 Qmk.
Import Qaa Qar Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 QzF.
Import Qa3 Qoa Qa6.
Import ProtectedGlobal Qau Qa8.
Import QLu QaM QIL QCI.
Import QG QT QQ QfG QaG QaH QJ Qap Qaz QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QHZ Qar Qb6 QDb Qkt Qa4 Qb1 QkL Qex QJg QbE.
Import QcI Qbq.
Open Scope N_scope.
  Definition YfzK {F}(start x:state 64 F):=YbZ start x/\YHb(dec_clock x).
  Theorem YfzL {F}(start head:state 64 F)cut:YfzK start(Qb6.Yc9 head) -> (forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<=clock y ->YfzK start x ->YfzK start y) ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<=clock x ->YfzK start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.
Lemma YfzM {F}(start x:state 64 F):YfzK start x ->YVa start x.
Proof. intros(B&_);exact(YfzE start x B). Qed.
Import QkL QJg Qhw.
  Lemma YfzN {F}(start s t:state 64 F)k:mapped s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k -> (forall ev,YF t ev ->Yae t ev) -> (forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') -> (YfDz s t k ->YbZ start t) ->YbZ start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Arena Run Work BufT Mono Rest.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfE0 s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YXf start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfE4 s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yo in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(YfzJ s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Import finite_map alist.
Import extra.
Import QT QJ QPa QG QPO Qoz Qtb QbL Qao QBG.
Import list.
Import QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QG QT QQ Qar QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk Qap QJ QaR QfR.
Import Qa3 Qb1 Qgz.
  Lemma YfzO {F}(start x:state 64 F):YbZ start x ->YfzK start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.
  Lemma YfzP {F}(start s:state 64 F):Yoe s ->YdzH start s -> (forall ev,YF s ev ->Yae s ev) ->YbZ start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch)Buf.
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Ymx s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp&Fp&_).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.
Import QjT QkL Qbz Qb1 Qgz QbM.
  Definition YfzQ {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YbZ start y.
  End QmD.
Module Q8M.
Import Qnl Qb8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qai QaH QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qah Qac QTs Qal3 Qk7 QdW QaJ QmD QfF QkL Qb6 QcI QbE QgI.
Import panLang.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma YfzR input ctxt s0 k b sys fin lower rv head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Yx1 Yk7 b sys ->reached QG.entry_call start body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->exists n,YAo 1 head=Some n/\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ydfa input ctxt s0 k sys fin rv lower D At Run Cut U P)as(b' &first&frame&rec&fee&n&B&R&Order&_&_&Entries).
assert(b'=b)by exact(Yfo start b' b(proj1 M)B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S&A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk7)Yon)b body first)by(rewrite<-A,<-S;exact R).
destruct(YfzA Yk7 Yon b first(path_mapped _ _ _ _ M Site)R')as(en&_&_&E&W).
assert(en=sys)by exact(Yfz9 _ _ _ _ E Entry);subst en.
destruct W as[<-|(v&mid&t&Ev&_&Cl&_&Rs)];[lia|].
pose proof(Yay _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_&_&Meter&Max&_);exists n;split;[exact Meter|lia].
Qed.
Lemma YfzS {F}(start head:state 64 F): (exists n,YAo 1 head=Some n/\ n<=30000002) -> (forall ev,YF head ev ->Yae head ev) ->YVa start(Yc9 head) ->YbZ start(Yc9 head).
Proof.
intros(n&Pot&_)Buf B.
apply(YfzP start(Yc9 head)(YdYB head n Pot)(YfE7 _ _ B)).
exact Buf.
Qed.
Import QYz QfC QaQ QZ QjT Q4y QC0 QeC Qa3 QbBv QwD Qab.
  Definition YI1 {F}(head:state 64 F):=forall ev rec,YF head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->exists l,YcF head ev rec/\YDQ head ev rec l/\Yl head ev 88=panSem.Word l/\ (forall a,Yev head ev a ->scratchStart<=w2n a) /\ Yl head l 16=panSem.Word(n2w 4) /\ (forall data,Yl head l 0=panSem.Word data ->scratchStart<=w2n data).
Theorem YfzT input ctxt s0 k lower head bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head -> (exists n,YAo 1 head=Some n/\ n<=30000002) ->Y4K head ->Y7 head bs tx msg fence first owns ->YI1 head ->Ywj start(Yc9 head)bs tx msg fence first.
Proof.
intros D start U P At Time(n&Credit&_)Place Rt Fields.
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(YdYB head n Credit)as Root.
pose proof(YfE8 start(Yc9 head)Root(YdzI input ctxt s0 k lower head D Un Pn At ltac:(lia)Root Place))as B.
split.
- apply(YfRF start(Yc9 head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0&rec0&tail&root&stack&S&N&Ch&L&Pk).
pose proof S as((A0&C0&_) &_).
unfold YF in A0,Ev;rewrite Ev in A0;injection A0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l&Ph&Pl&L88&_).
assert(Mi:mapped(Yc9 head))by exact Mh.
destruct(YfGh head(Yc9 head)ev rec eq_refl Mh Mi Ph)as(Pi&_).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' &R' &Ch).
pose proof Root as(p&r&E&R&Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
pose proof(Ymx(Yc9 head)p r _ Ch _(spill_root(Yc9 head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:Y7(Yc9 head)bs tx msg fence first owns).
{ apply(Yje head(Yc9 head)bs tx msg fence first owns Rt eq_refl eq_refl);intros;reflexivity. }
apply(YfGl(Yc9 head)bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l&_&_&_&Scr&_);exact Scr.
Qed.
End Q8M.
Module QbOY.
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
Import QN QbOQ QbFN Qvx Qau Qcy.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem YfzU {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:let Rows:=YbL s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in Rows L ->Rows R ->exists keep,Rows keep/\forall q,List.In q keep ->List.In q L/\List.In q R.
Proof.
intros Rows(prior& (rn&A) &Floor) (other& (rn' &B) &_).
destruct(Yfyn s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct B as(_&_&_&_&_&_&Ext' &Cv').
destruct(YfZ3 small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J&Reg);split;[exact J|].
destruct(Cv' _(proj2(proj1(Spec _)Reg)))as(r&K&Eq).
destruct RM as(hp&old&fresh&warm&Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite<-(Ya9 s hp hp r q T Q Eq).
Qed.
End QbOY.
Module QbOZ.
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
Import QbB5 QtO QLz QZ QT QU Qgz Qe0 QbW QdU Qaa QbB4 Qao QfC QbE QbDV QQ QB6 QN QbAV QdS Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition YfzV(ev rec a:word 64):= (exists off,off<64/\a=(rec+n2w off)%w) \/w2n ev<=w2n a.
Lemma YfzW {F}(s:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->YcF s ev rec ->Yjl s ev(YfzV ev rec).
Proof.
intros Fe Rlo(tab&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yo;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yo;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&S2).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[(off&Off&E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in*by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+destruct(S2 Low(c-1)ltac:(lia))as((hp&_&End&Limit) &_).
change(w2n Yy)with scratchStart in Limit;lia.
+specialize(S1 High);lia.
- lia.
Qed.
Import QYz.
Lemma YfzX {F}(s t:state 64 F)ev rec l:Yjl s ev(YfzV ev rec) ->Yl s ev 88=panSem.Word l ->Yl t ev 88=panSem.Word l -> (forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i) ->Yjl t ev(YfzV ev rec).
Proof.
intros(l0&data&count&cap&Old& (V0&V8&V16) &Rest)L T Keep.
rewrite L in Old;injection Old as<-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.
Definition YN9 {F}(s:state 64 F)ev rec l:= (w2n rec+104<=w2n l/\Yjl s ev(YfzV ev rec)) /\ YDQ s ev rec l/\Yl s ev 88=panSem.Word l.
Lemma YfzY {F}(s:state 64 F)ev rec tail l:YH ev ->xinv ev rec tail l s ->YN9 s ev rec l.
Proof.
intros Fe(S& (Act&_) &Pl&L).
split;[split;[|exact(YfzW s ev rec Fe(YcS s ev rec S)Act)]|exact(conj Pl L)].
destruct Act as(tab&keys&nodes&ord&cap&size&stride&_&_& (O1&O2&O3&O4&_) &_&Rb&Lh&_).
specialize(Lh l L);lia.
Qed.
Definition Y50 {F}(en:state 64 F)ev rec l(s:state 64 F):= (YaC s ev rec/\YN9 s ev rec l) /\Yae s ev/\YZ s/\ Yei en s ev rec/\Yik en s ev rec.
Lemma YfzZ {F}(en s t:state 64 F)ev rec l entry rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Y50 en ev rec l s ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Y50 en ev rec l t.
Proof.
intros M Fe Gap E Log((Sx& (Lo&Own) &Plx&L88) &Bf&Ba&Obs&Gas)Run.
pose proof(YcS s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Ba as(cursor&fb&sb& (Hc&Fb&Sb) & (A1&Lim&A3&A4&A5&Ac&A7&A8)).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,YfzV ev rec a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[(i&I& ->)|Hi];right;[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
change scratchStart with(w2n Yy)in Lim.
destruct(Yf84 s t ev entry cursor rv(YfzV ev rec)M Fe Hc Lim Band ltac:(right;rewrite Off by lia;lia)Own E Log Run)as(OwnT&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;exact A).
assert(Kg:forall k,List.In k YfP1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YfP2 s t _ k(proj1 M)I Run)).
assert(St:YaC t ev rec).
{ apply(YfP0 s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;left;exists off;split;[exact O|reflexivity]. }
split.
- split;[exact St|split].
+exact(conj Lo OwnT).
+split.
*intros b0 c0 B0 C0;apply Plx;unfold Yl in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
*unfold Yl in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(Yjs s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yl;apply Kev;unfold YnG in I;rewrite Off by lia;lia|exact Bf]|].
split.
+destruct Own as(l0&data&count&c&L0&Words&Sl&Lp&Pos&Fit&Span&_).
assert(Fls:YHm s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YfBs s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop& (d&n&c' &Hst&Hi&_) &_&Growth&Alg&_).
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
specialize(Alg Ac);repeat split;try lia;assumption.
+split.
*intros a A;rewrite Keep;[exact(Obs a A)|destruct A as([L|Hi] &_);[now left|right;lia]].
*refine(YqF en s t ev rec Gas St _);intros i I;apply Kev;rewrite Off by lia;lia.
Qed.
End QbOZ.
Module QbOa.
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
Import Qbw QeU QbOZ QtO QLz Qq0 QZ QT Qe0 QiH Qaa Qao Qb9 Qzn QCS QAe QbDX QbDi QQ Qbz Qax QhK Qac QeL Qaq QJ QbD QY QN QG Qkj Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma Yfza {F}(x t:state 64 F)ev rec l:YH ev ->YN9 x ev rec l -> (forall i,List.In i[8;88;232] ->Yl t ev i=Yl x ev i) -> (forall a,w2n rec+104<=w2n a<w2n ev ->memory t a=memory x a) ->YN9 t ev rec l.
Proof.
intros Fe((Low&Own) &Pl&L)K W.
assert(Lt:Yl t ev 88=panSem.Word l)by(rewrite K by(cbn;auto);exact L).
split;[split;[exact Low|]|split;[intros b c B C;apply Pl;rewrite<-K by(cbn;auto);assumption|exact Lt]].
refine(YfzX x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I;apply W;destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yfzb {F}(start en:state 64 F)ev rec l:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YfPG f=true ->YN site f args ->YcR(Yh guestFn_op_log)en(Y50 en ev rec l)site f args.
Proof.
intros Ms Root M Fe Gap site f args B Here x p ls rt r t At((Sx&Logs) &Bf&Ba&Ox&Gx)Enter Body Fl.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfPy start en rec[]ev rec[]Cs Root M(single_frame ev rec Fe Gap)site f args B Here x p ls rt r t At(conj Sx(conj Bf(conj Ba Ox)))Enter Body Fl)as(St&Bt&At' &Ot).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS x ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Finish:YN9 t ev rec l ->Yik en t ev rec ->Y50 en ev rec l t)by(intros A G;exact(conj(conj St A)(conj Bt(conj At'(conj Ot G))))).
assert(Same:memory t=memory x ->Y50 en ev rec l t).
{ intro Mem;apply Finish.
- apply(Yfza x t ev rec l Fe Logs);intros;unfold Yl;now rewrite Mem.
- refine(YqF en x t ev rec Gx St _);intros;unfold Yl;now rewrite Mem. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->Y50 en ev rec l t).
{ intros Name.
assert(Se:YcP f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct Logs as((Low&Own) &Pl&L).
destruct(Y6k _ en ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Pl L))Enter Body Fl)as(_&Pt&Lt).
apply Finish.
- split;[split;[exact Low|]|exact(conj Pt Lt)].
refine(YfzX x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:YmS ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:YuS x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(YDD _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- refine(YffL _ en ev rec M Fe Gap site f args _ Here x p ls rt r t At Gx Enter Body Fl).
destruct Name as[->|[->| ->]];[left|right|left];reflexivity. }
apply Ym0 in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(YAn x t _ args p ls rt r YfOp(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOX _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
apply Finish.
+apply(Yfza x t ev rec l Fe Logs).
*intros i I;unfold Yl;apply Hz;[rewrite Off by(cbn in I;intuition lia);lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in I;intuition lia);cbn in I;intuition lia.
*intros a Range;apply Hz;[lia|..];intro Eq;subst a;rewrite Off in Range by lia;lia.
+exact(Y12 start en ev rec Ms Fe Gap u t amount rv Hit Mu Gx Sx Bf Ba Arg Small Body).
- exact(Same(proj1(YAn x t _ args p ls rt r YfOq(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
End QbOa.
Module QbOb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnw Qao QiS Qjf Qaa QZ QaU QaG QG Qaf QJ Qaq SiteTracker Qab QbM QN QT Qw5.
Open Scope N_scope.
Import QwY QU1 Ql2 QQa QfZ Qcf.
  Theorem Yfzc input ctxt s0 k site x child args b ls rt outcome y off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->YF x child ->YH child -> (off=168 \/off=176) ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yah outcome ->Yl y child off=Yl x child off.
Proof.
intros D At Call Entry Active Fr Off Run Flow.
assert(C:code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ At)as Code.
assert(Body:b=YhR).
{ rewrite(Qcf.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
assert(High:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Low&Bound&_);change scratchEnd with 2965299200 in Bound.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfG4 input ctxt s0 k site x args ls rt child(child+n2w off)%w outcome y D At Call Entry Active Fr High(or_intror(ex_intro _ off(conj(or_introl Off)eq_refl))) (Y37 _ High)Run Flow).
Qed.
End QbOb.
Module QbOc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfG QZ Qdg QaM QJ QQ QN QT Qfv Qba Qaj Qab QaH QZT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QacV QbKc Q6n QcC Qav QbMD Q2v QxB Qae QiF Qc2 QaG.
Definition Yfzd(f:funname):=bool_decide(f=strlit "set_delegation").
Example delegation_body_origin:forallb(Yrn Yf9x Yfzd)(functions guestAst)=true/\ forallb(YaF(Yip Yf9x(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfze {F}(en entry:state 64 F):code en=Yi ->reached Ya1 en YcA entry ->Yx entry=Yx en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents).
destruct(Ygi Yf9x(fun _=>false)Yfzd Decl Parents Ya1 en entry YcA C eq_refl eq_refl At eq_refl)as(site&caller&Prior&_& [No|(f&args&ls&rt&Tag&Here&Call& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exact(Yfo3 en caller site args C Prior Here).
Qed.
Definition Yfzf {F}(en:state 64 F)msg:=exists key hp,Yn en hp/\w2n msg+176<=w2n hp/\sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yl en msg 32=Word key.
Theorem Yfzg {F}(en entry:state 64 F)ev msg:mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->reached Ya1 en YcA entry ->Yfzf en msg ->YfsU entry.
Proof.
intros M E Dom Cell At(key&hp&Ptr&Bound&Low&High&Slot).
pose proof(Yfze en entry(proj1 M)At)as Data.
assert(Mem:memory entry=memory en)by exact(f_equal fst Data).
assert(Gl:globals entry=globals en)by exact(f_equal snd Data).
assert(R:eval entry Y9z=Some(ValWord msg)).
{ change(eval entry(YgZ 112)=Some(ValWord msg));apply(Ye4 entry ev 112 msg); [rewrite Gl;exact E|rewrite(YbJ _ _ _ _ At);exact Dom|unfold Yl;rewrite Mem;exact Cell]. }
exists msg,key,hp;split;[exact R|split;[unfold Yn;rewrite Gl;exact Ptr|split;[exact Bound|split;[exact Low|split;[exact High|unfold Yl;rewrite Mem;exact Slot]]]]].
Qed.
End QbOc.
Module QKz.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa.
Open Scope N_scope.
Lemma Yfzh {F} (s:state 64 F)parent:mapped s ->YH parent ->forall i,i+8<=280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low&Hi&Al)i Fit Mod;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yo parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
End QKz.
Module QbOd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qtz Qmf QagC Qf9 QaA QaP QQ.
Import extra.
Import alist.
Lemma Yfzi {F} f args(s t:state 64 F)r:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YYG r ->r=None.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[[| | | |v| |]|]u];try solve[injection E as<- <-;contradiction].
destruct(negb _);injection E as<- <-;[contradiction|reflexivity].
Qed.
Theorem Yfzj {F}(s t:state 64 F)bs frame r:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 -> (forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(YrC,s)=(r,t) ->YYG r ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bl Fit Cells Run Good Held;pose proof(Yfzi _ _ s t r Run Good)as ->.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct(YdSH s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(O:Ya en(strlit "offset")(n2w 1))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
exact(proj2(YXW en z bs(n2w 1)a val Bl O Fit(Cells a Own)Body)).
Qed.
End QbOd.
Module QbOe.
Import finite_map.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb7 QaS QaP Qc7 Qab Qak Qah QiP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qah7 QaM QnM Qag3 QQv QbOd Qgr Qag QTQ QdP Qh1 QahG QahF.
Theorem Yfzk input ctxt s0 k b s low bs frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start YaO b ->YaK low(globals b) ->(forall a,cells frame a ->w2n a+8<=low) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 -> (forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->caller_path(Yvu(strlit "txroot"))tx_root_allocation s YaO b ->YlF YaO b(fun u=>holds frame(memory u))YdWS ->holds frame(memory b) ->holds frame(memory s).
Proof.
intros D start Sites At Floor Bound Bl Fit Apart Cut Other Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
apply(Ydrd YaO b frame YdWA(Yvu(strlit "txroot"))YdWC tx_root_allocation s YaO b C);try assumption;try apply lr0;try exact contextual_prefix_checked.
- intros p H;apply Ydrb;apply Bool.orb_true_iff in H as[Lit|Pure];[apply YdW9 in Lit;subst p|exact(YdW0 _ _ _ _ Pure)].
intros u v r Site Run Good Own.
destruct(Yai _ _(proj1 Qgr.block_pointer_after_init)YaO b _ u C eq_refl Site)as(_&Same).
apply(Yfzj u v bs frame r(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site)));try assumption;rewrite Same;exact Bl.
- intros site caller f args body ls rt Trace Here Check Entry.
pose proof(Yaa _ _ _ _ Trace)as Visit.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
apply Bool.orb_true_iff in Check as[W|Reader].
2:{ exact(Ydrc YaO b _(returning_memory_reader 8)site caller f args body ls rt C(YdW1 YaO b frame 8 C)Trace Here Reader Entry). }
pose proof Entry as(vs&_&Lookup&_);rewrite(Ydb _ _ _ _ C Trace)in Lookup.
apply Bool.orb_true_iff in W as[Paid|Fresh].
+destruct(bool_decide(f=strlit "decode_transaction"))eqn:Test.
*apply bool_decide_spec in Test;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_decode_transaction)by(eapply(Yak b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdWR input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
*apply(Other site caller f args body ls rt Trace Here);[unfold YdWS;rewrite Paid,Test;reflexivity|exact Entry].
+apply bool_decide_spec in Fresh;subst f.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_state_fresh_tx)by(eapply(Yak b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdW5 input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
Qed.
End QbOe.
Module QbOf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaP Qaa QgX Qafc QY QJ Qaq SiteTracker QbY Qb7 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc7 QSc Qaf QY QeL QT Qag1 QaP Qsw QaM Qag3 QahA QahB Qag Qgr QdP QbOe QahG Qay Qey.
Definition Yfzl {F}(start:state 64 F) (obligation:state 64 F ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->Prop):=forall block b site caller args pl arr mark n(bo bs:word 64),reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y3A 2 ->reached Yi8 block YaO b ->lreach YaO b site caller ->Ya b(strlit "pl")pl ->FLOOKUP(globals caller)YYQ=Some(ValWord arr) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YaK(w2n bo+88)(globals b) ->w2n(pl+n2w 56)%w+8<=w2n bs ->w2n bs+80<=w2n arr ->w2n(YD bs)+64<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->holds(YdRr pl arr mark n)(memory b) ->obligation b bo bs pl arr mark n.
Definition Yfzm {F}(start:state 64 F):=Yfzl start(fun b bo bs pl arr mark n=>YlF YaO b(fun u=>holds(YdRr pl arr mark n)(memory u))YdWS).
Theorem Yfzn input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->Yfzm start ->YdWG start.
Proof.
intros D start Sites Writers block b s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held.
destruct(YdWF input ctxt s0 k block site caller args pl arr D Sites At Path Here Pl Ptr)as(bs&Block&Before&After&Key).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yai _ _(proj1 Qgr.block_pointer_after_init)Yi8 block _ b(YJ _ _ C _ _ At)eq_refl Reach)as(_&Same).
assert(Bs:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by(now rewrite Same).
apply(Yfzk input ctxt s0 k b s(w2n bo+88)bs(YdRr pl arr mark n)D Sites(reached_trans _ _ _ _ _ _ At Reach)Floor).
- intros a Own;specialize(Below a Own);lia.
- exact Bs.
- pose proof(w2n_lt arr);lia.
- intros a[Eq|(j&J& [->| ->])].
+change(a=(pl+n2w 56)%w)in Eq;subst a;left;lia.
+right;rewrite(Yo arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
+right;unfold YmO;rewrite(Yo arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia.
- exact Cut.
- assert(Trace:lreach YaO b site caller)by(exact(YdS1 _ _ _ _ _ _(YAH _ _ _ _ _ Cut)Rest)).
assert(Pb:Ya b(strlit "pl")pl).
{ unfold Ya in*;rewrite(Yjq(strlit "pl")YaO b site caller ltac:(vm_compute;reflexivity)Trace)in Pl;exact Pl. }
exact(Writers block b site caller args pl arr mark n bo bs At Path Here Which Reach Trace Pb Ptr Bo Bs Floor Before After Key Room Gap Held).
- exact Held.
Qed.
End QbOf.
Module QbOg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdG QbY Qrg Qmf Qcc Qvs QCt Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yha:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbT.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab.
Import Qaa QWu Qiz.
  Lemma Yfzo {F}(s:state 64 F)bo arr pl rows n bs ws:w2n pl+64<=w2n bo ->catalog s bo arr pl rows n bs ws ->forall c,c=ws \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w ->catalog s bo arr pl rows n bs c.
Proof.
intros Order C.
pose proof C as((_&PlLow&Fit&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
assert(Word:forall off,16<=off<=56 ->catalog s bo arr pl rows n bs(pl+n2w off)%w).
{ intros off Bound;apply(YeYr s bo arr pl rows n bs ws _ C);rewrite Yo by(pose proof(w2n_lt bo);lia);lia. }
intros c[-> | [-> | ->]];[exact C|apply Word;lia|apply Word;lia].
Qed.
End QbOg.
Module QbOh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaal QEL QT Qae QdQ Qau QaP QaT.
Open Scope N_scope.
Import Qarw QaZU Qas0 Qit QcJ QaE.
Theorem Yfzp {F}(s t:state 64 F)w bo arr idx suffix stop hp next:withdrawal_tables s bo arr idx w ->Ye4S s w bo arr suffix stop ->Yn s hp ->Yn t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t hp(w_log w) ->Ye4S t w bo arr suffix stop.
Proof.
intros St(Order&Low&Room&Rows&h&a&d&e&Ph&Top&Group)Hp Next Grow D B Frame.
unfold Yn in Ph;rewrite Hp in Ph;injection Ph as<-.
destruct St as(old&aa&dd&ee&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_).
assert(End:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Order|split;[exact Low|split;[exact Room|split]]].
- apply(Ye4T s t w suffix stop Rows End D);intros b n cell[(-> & ->)|(-> & ->)] [L H];apply Frame;lia.
- exists next,a,d,e;split;[exact Next|split;[lia|]].
eapply(Ycxm s t hp next _ _ Group Grow D B);intros x Bound Away;apply(Frame x Bound).
apply(Away(w_log w)YP);left;unfold YZc,YcyG,journal_output_regions;auto 8.
Qed.
End QbOh.
Module QbOi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal QkY Qac Qas0 QbOh QDH QaA.
Theorem Yfzq {F}(s t:state 64 F)bo arr idx w dest key val ret suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye4S s w bo arr suffix stop ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ye4S t w bo arr suffix stop.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0y(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y41 s en).
{ intros k Mem;rewrite G;cbn[YxH List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2x s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yfzp s en w bo arr idx suffix stop hp next State Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Ye4U en fin bo arr idx w suffix stop dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(Ye4S(Yj t)w bo arr suffix stop);rewrite Frame;exact Out.
Qed.
Lemma Yfzr {F}(s t:state 64 F)bo arr idx w f key v addr val suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye4S s w bo arr suffix stop ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->Ye4S t w bo arr suffix stop.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YFf f)=Some(ValWord(YKx w f)))by(destruct f;first[eapply YDg;[exact Bs|exact Bslot]|eapply YDg;[exact Ts|exact Rd]|eapply YDg;[exact Ts|exact Wr]]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFf f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3F bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YKx w f=w_bt w \/YKx w f=w_rd w \/YKx w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ye4S en w bo arr suffix stop)by(exact Pass).
change(Ye4S z w bo arr suffix stop);destruct f;first[exact(Ye4U en z bo arr idx w suffix stop _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|exact(Yfzq en z bo arr idx w _ addr val rv suffix stop M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbOi.
Module QbOj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEL Qit Qcq Qae.
Open Scope N_scope.
Import Qas0 QDn QIT QauP.
Inductive withdrawal_layout_kind:Type:= |PassiveLayout(suffix stop:word 64) |ActiveLayout(payload rows count:word 64)(builder:builder_region) |IndexedLayout(payload rows count buf:word 64).
Definition Yfzs {F} layout(s:state 64 F)w bo arr:=match layout with|PassiveLayout suffix stop=>Ye4S s w bo arr suffix stop|ActiveLayout pl rows n builder=>Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder|IndexedLayout pl rows n buf=>Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ YFg s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf end.
Lemma Yfzt {F}(s t:state 64 F)pl rows n bo arr w builder:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yfzs(ActiveLayout pl rows n builder)s w bo arr ->Yfzs(ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.
Lemma Yfzu {F}(s t:state 64 F)pl rows n bo arr w buf:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yfzs(IndexedLayout pl rows n buf)s w bo arr ->Yfzs(IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B(Group&Index);split;[exact(Yfzt s t pl rows n bo arr w(BuilderKeyBuffer buf)M G D B Group)|].
pose proof Group as(hp&old&fresh&H&A&Hi&_).
apply(YeBH s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)hp hp buf Group H);try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all:try solve[unfold Yn;rewrite G;exact H].
all:try solve[split;lia].
intros x _ _;exact(f_equal(fun m:word 64 ->_=>m x)M).
Qed.
End QbOj.
Module QbOk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QEL Qit Qcq QbC Qbl Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qkv QQ QT QEL QbC Qab QU Qau QaT.
Theorem Yfzv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret:Ya3 s bs pl rows n bo arr tx log builder ->List.In spec(if block then block_rows++[YaJ]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(proj1(Ycyu s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run)).
rewrite Width;exact(Yyw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yfzw {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)log builder -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya3 t(w_bs w)pl rows n bo arr(w_ts w)log builder.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yfzv s t _ _ _ _ _ _ _ _ _ true YaJ _ key value ret Group ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yfzv s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret Group ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yfzv s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret Group ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbOk.
Module QbOl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal QkY Qac QDH QaA Qcq QavG QbOk.
Theorem Yfzx {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya3 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0y(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y41 s en).
{ intros k Mem;rewrite G;cbn[YxH List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2x s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDZ s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(Yfzw en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(Ya3(Yj t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma Yfzy {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->Ya3 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YFf f)=Some(ValWord(YKx w f)))by(destruct f;first[eapply YDg;[exact Bs|exact Bslot]|eapply YDg;[exact Ts|exact Rd]|eapply YDg;[exact Ts|exact Wr]]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFf f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3F bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YKx w f=w_bt w \/YKx w f=w_rd w \/YKx w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(Ya3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);destruct f;first[exact(Yfzw en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yfzx en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbOl.
Module QbOm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QEL Qit Qcq QbC Qbl Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QQ QT QEL QbC Qab QU Qau QaT QauS QIT.
Theorem Yfzz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret buf:Ya3 s bs pl rows n bo arr tx log builder ->YFg s bs pl rows n bo arr tx log builder buf ->List.In spec(if block then block_rows++[YaJ]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YFg t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeBL s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Index Run).
rewrite Width;exact(Yyw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yg00 {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)log builder ->YFg s(w_bs w)pl rows n bo arr(w_ts w)log builder buf -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YFg t(w_bs w)pl rows n bo arr(w_ts w)log builder buf.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yfzz s t _ _ _ _ _ _ _ _ _ true YaJ _ key value ret buf Group Index ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yfzz s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret buf Group Index ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yfzz s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret buf Group Index ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbOm.
Module QbOn.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QEL QhE QaE Qit Qcq QdQ QbC Qdi Qbl Qa0 Qad Qae QbG QcP Qat.
Open Scope N_scope.
Import QIT QcA Qau QbO Qbh Qa8 Qb2.
Lemma Yg01 {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y41 s t ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YFg s bs pl rows n bo arr tx log builder buf ->YFg t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W Name Live;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Gr':Yd6 t next owns(old++fresh)).
{ apply(Ycxm s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log YP);left;unfold YbC;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaV t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold Yn in P;rewrite Ht in P;injection P as<-.
destruct(YqU t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yf8 s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(Ydo s hp r b len Ready Seg).
unfold YC in Cell;apply W;unfold log;lia.
Qed.
End QbOn.
Module QbOo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal QkY Qac QDH QaA Qcq QavG QbOm QbOn Qb2 QIT.
Theorem Yg02 {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YFg s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YFg t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0y(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y41 s en).
{ intros k Mem;rewrite G;cbn[YxH List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2x s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDZ s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg01 s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(Yg00 en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(YFg(Yj t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma Yg03 {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YFg s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->YFg t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YFf f)=Some(ValWord(YKx w f)))by(destruct f;first[eapply YDg;[exact Bs|exact Bslot]|eapply YDg;[exact Ts|exact Rd]|eapply YDg;[exact Ts|exact Wr]]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFf f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3F bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YKx w f=w_bt w \/YKx w f=w_rd w \/YKx w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(YFg z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);destruct f;first[exact(Yg00 en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg02 en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbOo.
Module QXV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qaap Qaar QDH QaY QSv Q1F Qaaq Qbc QbB QhJ QbOi QbOh QbOj QbOl QbOo Qas.
Section PassiveCommit.
Variable layout:withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=withdrawal_tables s bo arr idx w/\Yfzs layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yj t=Yj s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(Yj t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd3E F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd3F bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(Yfzu s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(Yfzt s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yn t hp)by(unfold Yn;now rewrite G).
eapply(Yfzp s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd3I s t bo arr idx w f key v addr val M W L H K V Run)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yfzr s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(Yfzy s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(Yfzy s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)M W(proj1 P)L H K V Run)|exact(Yg03 s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)buf M W(proj1 P)(proj2 P)L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaE(YFe TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(Yke _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAB(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3K s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YRA s t ret M(Yd3D _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaE(YAB(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3J s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Clear);exact A).
destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(Yke _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Write);exact A).
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(Yke _ _ _ _ End)).
destruct(Yq9 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3J b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End PassiveCommit.
Definition Yg04(suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout(PassiveLayout suffix stop)F.
End QXV.
Module QbOp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEL QaE Qit Qcq QbC Qad Qae QbG QcP Qat.
Open Scope N_scope.
Import QcA Qau QbO Qa8 Qb2 Qe3 Qb3O QUf QdB QQ.
Import Parameters.
Theorem Yg05 {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->w2n hp<=w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->w2n log+YP<=floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State(h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Span D B W Name Accounts Limit.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yn in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YP).
{ left;unfold YbC;right;right;right;left;right;auto. }
assert(Bo:YoL s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]. }
assert(Tf:YoL s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YC b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Ydo s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YP base len Journal Seg)as Out.
unfold YC in Cell;unfold YU in Out;apply W;lia. }
destruct(Ye9v s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
exists next,parts,records,zones;split.
- exact(Yemc s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(YqU s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yn in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(YqU t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Yf8 s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Ydo s hp r base len Ready Seg).
unfold YC in Cell;apply W;unfold log;lia.
Qed.
End QbOp.
Module QbOq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QEL Qit Qcq QbC Qbl Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QQ QT QEL QbC Qab QU Qau QaT QFw Qe3 Qay.
Theorem Yg06 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)spec dest key value ret:let builder:=BuilderKeyBuffer buf in Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->List.In spec(if block then block_rows++[YaJ]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeDp s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(Yyw bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Corollary Yg07 {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in withdrawal_tables s bo arr idx w ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg06 s t bs pl rows n bo arr tx log buf cell directory floor true YaJ _ key value ret Group Catalog Cell Buf Code ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg06 s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 8 20 24 32)_ key value ret Group Catalog Cell Buf Code ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg06 s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 16 20 24 32)_ key value ret Group Catalog Cell Buf Code ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbOq.
Module QbOr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaE QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal QkY Qac QDH QaA Qcq QavG Qb2 Qe3 QbOp QbOq Qay Qas.
Theorem Yg08 {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n log+YP<=floor -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y0y(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y41 s en).
{ intros k Mem;rewrite G;cbn[YxH List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd2x s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDZ s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg05 s en pl rows n bo arr idx w hp next buf cell directory floor M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(Yg07 en fin pl rows n bo arr idx w buf cell directory floor dest key val rv In Entry Current Cell Buf Code Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.
Lemma Yg09 {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->withdrawal_tables s bo arr idx w ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n log+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YFf f)=Some(ValWord(YKx w f)))by(destruct f;first[eapply YDg;[exact Bs|exact Bslot]|eapply YDg;[exact Ts|exact Rd]|eapply YDg;[exact Ts|exact Wr]]).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YFf f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3F bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YKx w f=w_bt w \/YKx w f=w_rd w \/YKx w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya3 en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z(set_locals(locals s)z)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(Yg07 en z pl rows n bo arr idx w buf cell directory floor _ addr val rv S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg08 en z bo arr idx w _ addr val rv pl rows n buf cell directory floor M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbOr.
Module QYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qs8 QaE QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qaap QDH QaY QSv Q1F Qaaq Qbc QbB QhJ QbOi QbOj QbOl QbOo QbOr QbOp Qe3 QXV Qay Qas.
Definition Yg0A {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=withdrawal_complete_tables_layout(IndexedLayout pl rows n buf)s bo arr idx w/\ withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Section CatalogCommit.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YD(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0A s bo arr idx w pl rows n buf cell directory floor.
Lemma Y7r {F}(s t:state 64 F):Yj t=Yj s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame(Tables&Catalog);split.
- exact(complete_tables_at_frame_layout(IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.
Lemma Yg0B {F}(s t:state 64 F):mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B(Tables&Catalog);split.
- exact(complete_tables_same_layout(IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp&a&d&e&H&_&High&_).
refine(Yg05 s t pl rows n bo arr idx w hp hp buf cell directory floor M(proj1(proj2 Tables)) (proj1 Tables)Catalog H ltac:(unfold Yn;rewrite G;exact H)ltac:(lia)D B _ ltac:(now rewrite G)ltac:(now rewrite G)JournalFloor).
unfold Yyp;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.
Lemma Yg0C {F}(s t:state 64 F)f key v addr val:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YFe f key v,s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Lo Hi K V Run;split.
- exact(write_complete_return_layout(IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(Yg09 s t bo arr idx w f key v addr val pl rows n buf cell directory floor M(proj1 Tables)(proj1(proj2 Tables))Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.
Lemma Yg0D {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(YaE(YFe TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(Y7r u t(Yke _ _ _ _ End));exact(Yg0C s u TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yg0E {F}(s t:state 64 F)addr val e1 e2:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YAB(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3K s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(Y7r fin t Exit(Yg0D en fin addr val rv Me(Y7r s en Entry W)Lo Hi K Va E)).
Qed.
Lemma Yg0F {F}(s t:state 64 F)ret:mapped s ->catalog_complete s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(YRA s t ret M(Yd3D _ _ _ _ _(proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yg0B s t M Mem Gl D B S).
Qed.
Lemma Yg0G {F}(s t:state 64 F)addr ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(YaE(YAB(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3J s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(Y7r fin u Exit(Yg0F en fin v Me(Y7r s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Clear);exact A).
destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(Y7r z t(Yke _ _ _ _ End));exact(Yg0E u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem Yg0H {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(YaE(YAB(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yg0E s u addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Write);exact A).
destruct(Ybc _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:catalog_complete b)by(exact(Yg0B u b Mu Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q b last ret eq_refl Tail)as(z&Test&End)end.
eapply(Y7r z);[exact(Yke _ _ _ _ End)|].
destruct(Yq9 _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3J b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(Y7r fin z Exit(Yg0G en fin addr v0 Me(Y7r b en Entry Up)Lo Hi Addr E)).
Qed.
End CatalogCommit.
End QYL.
Module QbOs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import Qbk.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 QG Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ Qag QhE Qit Qaak Qaal Qac Qaap QDH Qbk QSv Qaaq Qg0 Qaq Qcj Qeb.
Import SourceSemantics.
Import QtL QC3 QavH QIT QbOn Qb2.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family YgN=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcq.
Theorem Yg0I {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YFg s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(YgN,s)=(None,t) ->YFg t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgH s).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(YgN,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg01 s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(Ycau s t hp Ms Hp Hi Run);lia.
- exact(Yap _ _(proj1 empty_keeps_index) (YgN,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
Qed.
End QbOs.
Module QbOt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai Qaf QG Qaw Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ Qag QhE Qit Qaak Qaal Qaap QDH QSv Qaaq QcX Qcv Qhp QhG.
Import SourceSemantics.
Import QcY.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yrx)(functions guestAst)&&keeps_key k Yrx after_block_read)YxH=true.
Proof. vm_compute;reflexivity. Qed.
Import Qah.
Local Opaque guestAst Yi.
Import Qas0.
Theorem Yg0J input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->Ye4S en w bo arr suffix stop ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ye4S last w bo arr suffix stop.
Proof.
intros D start At St(Slo&BaseLow&Room&Rows&h&aa&dd&ee&P0&Top&Group)Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
unfold Yn in P0;rewrite Hp in P0;injection P0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(Ye4T en last w suffix stop Rows FitTx Dom);intros b n cell[(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(Yyc en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Ydo en hp row b n(proj1(proj1 Group row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yq Ynm]in L;lia.
Qed.
End QbOt.
Module QbOu.
Import QFq Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeF QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai QG Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qac Qaap QDH QaY QSv Qaaq QhJ QGh Qj9 QcX QaV QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import Ql1 QxO Qcb Qah.
Local Opaque guestAst Yi.
Import QXV QbOt QbOj Qqu.
Section Lift.
Variable layout:withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaE(YFe BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout layout)u t _ _ _ _(Yke _ _ _ _ End));exact((write_complete_return_layout layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout)en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout)last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqn _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout layout)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account_optional)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(YFB input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd3O input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0J input ctxt s0 k en last bo arr idx w nib lower v suffix stop D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia))| |].
- apply(Yd6C input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder nib v D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj2 W));[exact Floor'|exact End|lia].
- split.
+apply(Yd6C input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W)));[exact Floor'|exact End|lia].
+apply(YeD0 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End QbOu.
Module QbOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import Qbk.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 QG Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qac Qaap QDH Qbk QSv Qaaq Qg0 Qaq Qcj Qeb.
Import SourceSemantics.
Import QtL QC3 Qas0 QbOh.
Theorem Yg0K {F}(start s t:state 64 F)bo arr idx w suffix stop:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->withdrawal_tables s bo arr idx w ->Ye4S s w bo arr suffix stop ->evaluate(YgN,s)=(None,t) ->Ye4S t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgH s).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(YgN,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yfzp s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(Ycau s t hp Ms Hp Hi Run);lia.
Qed.
End QbOv.
Module QbOw.
Import QbOs Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai QG Qaw Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qac Qaap QDH QSv Qaaq QbB QhJ QY.
Import SourceSemantics.
Import Ql1 Qcb Qah.
Local Opaque guestAst Yi.
Import QbOu QGR QtL Qfn QbOv QXV QbOj QavH.
Section Complete.
Variable layout:withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout layout)mid t _ _ _ _(eq_trans Exit(Yke _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye6B start b mid bo arr idx w M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0K start b mid bo arr idx w suffix stop M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|exact(YeDa start b mid bo arr idx w pl rows n builder M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|split;[exact(YeDa start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))Call)|exact(Yg0I start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B))Call)]].
Qed.
End Complete.
End QbOw.
Module QbOx.
Import QbOn Qas Qb2.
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
Import Qagc Qbc QaD QT Qaan QU QQ Qac QJ Qab Qfn Qbk QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagd QbOw QXV QbOj QbOh QavG Qaak QhE QEL Qai QG Qcb Qah Qit QSv QDH QaN QhJ.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Section Complete.
Variable layout:withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_complete_tables_layout layout s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y41 s t ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t hp(w_log w) -> (match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)|_=>True end) ->withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W Name;split;[exact(Yd2x s t bo arr idx w hp next St H N A Span Gl D B W)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yfzp s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span)D B W)|exact(YeDZ s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(YeDZ s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next(proj1 Pass)St H N A Span Gl D B W)|exact(Yg01 s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next buf(proj1 Pass)St H N A Span Gl D B W Name(proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd36,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd36 b)in Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6V&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaE Y02 YXS b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdU0 b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YXS u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUI _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxN st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YxN mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd38 st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTy b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YxH List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YE9];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybm _ _ _ _ StoreRun))as Lmid.
destruct(YaE(YAB(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3K mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Yke _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End QbOx.
Module QbOy.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Parameters.
Import QT QhC Qaa QSv.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(YgU rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,YgU;rewrite Yo by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=YAB(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End QbOy.
Module QYU.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QXV QbOj QhE QEL Qai QG Qaf Qcb Qah QaA Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOx QbOy Qask QhC Qkd QaZ Qdx QaM QaIk QdO QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout:withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgU rows(n2w j)44) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybg s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAB;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change((withdrawal_complete_tables_layout layout)z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w: (withdrawal_complete_tables_layout layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[YxH List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YvS _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuZ s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YvS _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YQw)=_=>set(b:=YQw)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6X _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya2 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(YgU rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya2 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(Yhx(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(Yhx(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(Yhx(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
Definition Yg0L(suffix stop:word 64) := @withdrawal_loop_complete_layout(PassiveLayout suffix stop).
End QYU.
Module QZA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai QG Qs8 QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qaap QDH QSv Qaaq.
Import SourceSemantics.
Import QcY Ql1 Qasb Qcb.
Local Opaque guestAst Yi.
Import Qasc QGR Qrl.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasg Qash Qasi Qasj QaIk QaM.
Import alist.
Import Qask Qasl QYE Qat0.
Theorem Yg0M input ctxt s0 k out bo arr idx w rows n lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(Ye78 input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front(or_introl(conj Before Journal))Below).
Qed.
End QZA.
Module QZk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcJ QaT Qa8 Qau QaP Qan.
Open Scope N_scope.
Import QEL Qc4 QG QQ QJ Qai Qby.
Import Qas0 Qarz Qa7 Qez Qag ProtectedGlobal Qaf.
Theorem Yg0N {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YFx s bo arr idx ->exists w suffix stop,withdrawal_tables t bo arr idx w/\Ye4S t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(YcyI start s t lower bo arr idx M B At U P Cut Run S)as(w&State).
destruct(Ye4P start s t lower bo arr idx M B At U P Cut Run S)as(stop&buf&log&bs&bt&ts&Sk0&J0&Bs&Bt&Ts&Hp&rd&wr&storage&a&d&e&Rd&Wr&St&Lr&Lw&Ls&End&suffix&Low&High&Rows&Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old&aa&dd&ee&H&Al&Fit&Sk&J&Cap&Bs' &Ts' &_&_&_&_&_&Floor&Gap&Gap2&_&_&_&_&_&Bt' &Rd' &Wr' &St' &_).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_&_&_&_&_&Closed&_).
exact(Yap _ _ Closed(_,s)C(eq_refl:keeps_key sk_key Ydx Qc4.fresh_tx_call=true)_ _ Run). }
destruct journal_globals_fixed as[(_&Fixed)_].
pose proof(Yap _ _ Fixed(_,s)C(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_&BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_&RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_&WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_&ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n YG)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End QZk.
Module QbOz.
Import QFq Qas Qcq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeF QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai QG Qs8 QaE QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ QhE Qit Qaak Qaal Qac Qaap QDH QaY QSv Qaaq QhJ QGh Qj9 QcX QaV QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import Ql1 QxO Qcb Qah.
Local Opaque guestAst Yi.
Import QXV QbOt QbOj Qqu.
Import QYL Qwt Qwq Qeu Qel QdB Qas Qay.
Section CatalogReads.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YD(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0A s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame:= (Y7r bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write:= (Yg0C bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).
Lemma Yg0O {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(YaE(YFe BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply(AtFrame u t(Yke _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem Yg0P {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->catalog_complete en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1)Mm(AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqn _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(Yg0O en f addr r Me(AtFrame z en Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem Yg0Q input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out opt s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yg0P s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here(Tables&Catalog)End Ct;pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YFB input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(bs&nib&B&Nib&Above).
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
assert(Front:w2n YG<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h&aa&dd&ee&H0&A0&Max&K0&J0&Cap0&B0&T0&Low&KeyEnd&LogEnd&OutEnd&TxEnd&StartFloor&_);exact StartFloor. }
assert(Group:Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+exact(Yd3O input ctxt s0 k en last bo arr idx w nib lower v D Visit(proj1 Tables)Order Nib Above U P End Ct').
+split.
*exact(Yd6C input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front End Ct').
*exact(YeD0 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D Visit Nib Above U P Group(proj2(proj2 Tables))Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeK en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yvw en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeCz input ctxt s0 k en last lower h0 directory parts records zones(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeD2 input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End QbOz.
Module QbP0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qh7 Qhx.
Import lemmas.
Import Qbk QaD.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 Qai QG Qaw Qs8 QaE QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ Qag QhE Qit Qaak Qaal Qac Qaap QDH Qbk QSv Qaaq QbB QhJ QY Qg0 Qaq Qcj Qeb.
Import SourceSemantics.
Import QtL QC3 QGR QavH Qb2.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family YgN=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcq.
Import QbOp Qe3 Qas QbOz QYL QbOs Qay Qcb Qah Qfn.
Example empty_keeps_catalog:forallb(Qag.entry_ok(strlit "bal_accounts")empty_account_family)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")empty_account_family YgN=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg0R {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->withdrawal_tables s bo arr idx w ->Ya3 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n(w_log w)+YP<=floor ->evaluate(YgN,s)=(None,t) ->withdrawal_scan_catalog t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgH s).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(YgN,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yg05 s t pl rows n bo arr idx w hp next buf cell directory floor Ms Group St Catalog Hp Pt(conj Size Bound)Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(Ycau s t hp Ms Hp Hi Run);lia.
- exact(Yap _ _(proj1 empty_keeps_index) (YgN,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
- exact(Yap _ _(proj1 empty_keeps_catalog) (YgN,s)(proj1 Ms)(proj2 empty_keeps_catalog)_ _ Run).
Qed.
Theorem Yg0S input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->Yg0A s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YD(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg0A t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C.
pose proof(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YwS in Run,Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Yg0A z bo arr idx w pl rows n buf cell directory floor).
{ apply(Yg0Q bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor input ctxt s0 k out en z addr lower v D Out Here(Y7r bo arr idx w pl rows n buf cell directory floor s en eq_refl W)Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(Y7r bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(YaE(If Yro YgN Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(Y7r bo arr idx w pl rows n buf cell directory floor mid t(eq_trans Exit(Yke _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out YgN b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YgN Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(Ye6B start b mid bo arr idx w M(Yac _ _ _ D)FromStart(proj1(proj1 B))Call)|].
split.
+exact(YeDa start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yac _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))Call).
+exact(Yg0I start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yac _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B)))Call).
- exact(Yg0R start b mid bo arr idx w pl rows n buf cell directory floor M(Yac _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End QbP0.
Module QbP1.
Import Qas Qb2.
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
Import Qagc Qbc QaD QT Qaan QU QQ Qac QJ Qab Qfn Qbk QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagd QbOj QhE QEL Qai QG Qcb Qah Qit QSv QDH QaN QhJ.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QYL QbP0 QbOp Qay QaE QbOx.
Theorem Yg0T input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out credit_body s ->Yg0A s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YD(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg0A t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>Yg0A x bo arr idx w pl rows n buf cell directory floor)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd36,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd36 b)in Next.
lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in*end.
assert(Zs:Complete z).
{ apply(Yg0S input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter(Y7r bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(Y7r bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp&Ye6V&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaE Y02 YXS b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdU0 b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YXS u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUI _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxN st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YxN mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd38 st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTy b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:Complete mid).
{ destruct Fm as(G&Old).
assert(Ptr:Yn mid(Yab hp(n2w 56)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(Yab hp(n2w 56)))by(unfold Yab;apply aligned_align).
assert(Span:w2n hp<=w2n(Yab hp(n2w 56))<=w2n Yy)by(lia).
assert(Gl:Y41 b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YxH List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:Yyp b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(Yag false)=FLOOKUP(globals b)(Yag false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout(IndexedLayout pl rows n buf)b mid bo arr idx w hp(Yab hp(n2w 56)) (proj1 State)H Ptr Align Span Gl Dom Byte Framed Key).
- exact(Yg05 b mid pl rows n bo arr idx w hp(Yab hp(n2w 56))buf cell directory floor Mb(proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydi b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YE9];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybm _ _ _ _ StoreRun))as Lmid.
destruct(YaE(YAB(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(after_commit&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3K mid after_commit(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact(Y7r bo arr idx w pl rows n buf cell directory floor f t(eq_trans End(eq_trans Finish(eq_trans(Yke _ _ _ _ R)Exit))) (Yg0H bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor en f addr hp v Me(Y7r bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QbP1.
Module QZl.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbOj QEL Qai QG Qaf Qcb Qah QaA Qit QSv QDH.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbOx QbOy Qask QhC Qkd QaZ Qdx QaM QaIk QdO QY QaE.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QYL QbP1 QbOp QYU Qay Qas.
Section CatalogCreditRows.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows Yg0U buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YD(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0A s bo arr idx w pl input_rows Yg0U buf cell directory floor.
Local Abbreviation AtFrame:= (Y7r bo arr idx w pl input_rows Yg0U buf cell directory floor).
Theorem Yg0V input ctxt s0 k out s t rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(YgU rows(n2w j)44) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YJ _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybg s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YAB;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
apply(AtFrame z(set_locals(locals s)z)eq_refl).
exact(Yg0T input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows Yg0U buf cell directory floor D Out Path(AtFrame s en eq_refl State)Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.
Lemma Yg0W {F}(s t:state 64 F):mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Run;split.
- exact(withdraw_reset_complete_layout(IndexedLayout pl input_rows Yg0U buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Hi&_).
refine(Yg05 s(set_global(strlit "journal_n")(ValWord(n2w 0))s)pl input_rows Yg0U bo arr idx w hp hp buf cell directory floor M(proj1(proj2 Tables))(proj1 Tables)Catalog H _ ltac:(lia)eq_refl eq_refl _ _ _ JournalFloor).
+unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+intros x Old Outside;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yg0X input ctxt s0 k out s t rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YvS _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuZ s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YvS _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YQw)=_=>set(b:=YQw)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6X _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya2 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(YgU rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(Yg0B bo arr idx w pl input_rows Yg0U buf cell directory floor CellFit BufFit CodeFit JournalFloor b en Mb Mem G Dom Byte(AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yg0V input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya2 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(YI _ _ _ _ Credit(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out At)))as Mm.
pose proof(Yg0W mid after Mm Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem Yg0Y input ctxt s0 k out rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->catalog_complete s ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8K s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfF withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(Yg0X input ctxt s0 k out(dec_clock s)mid rows j n lower D Out Here(AtFrame s(dec_clock s)eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(Yhx(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(Yhx(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(Yhx(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CatalogCreditRows.
End QZl.
Module QZB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag Qby.
Import Parameters.
Import Qa7 Qbg.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe Qrg QEL.
Import QYL QZl Qbg Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example withdrawal_key_checks:Yfu Yea YcQI YOX YiM=false/\ keeps_key sk_key Ydx YiM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
    End QZB.
Module QZ9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat QcP QbG Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QFO QVa QWU QMw QVW QJa Qe3 QeN QdB QjQ Qas QaD.
Theorem Yg0Z {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YPb off,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGB off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeG9 initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcL parts records zones b n ->YcL more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YTE in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
Lemma Yg0a {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder(cell:word 64)off:mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Ya3 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YPb off,s)=(None,t) ->Yql s ->Yql t.
Proof.
intros M At In G Front Prior Run(ts&storage&Ts&Slot&Zero).
pose proof G as(h&os&fs&_&_&_&_&_&_&Tx&_).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(YeGC initial s t bs pl rows n bo arr tx log builder cell storage off M At In G Front Prior Slot Zero Run)as(Next&Ptr&Count&_).
pose proof Next as(h' &os' &fs' &_&_&_&_&_&_&Tnext&_).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.
Theorem Yg0b {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial Yin s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yin,s)=(Some(panSem.Return rv),t) ->exists mid,reached Yin s YUu mid/\ evaluate(YUu,mid)=(Some(panSem.Return rv),t) /\ Ya3 mid bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Yql s ->Yql mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached Yin s Yin s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Yql s ->Yql s)by auto.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaE p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yin s(YPb off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg0Z initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);assert(E:Yql s ->Yql mid)by(intro Begin;exact(Yg0a initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yin s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End QZ9.
Module QPS.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbV QU Qcz.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qau Qa0.
Import alignment.
Import QbC Qcq.
Import extra.
Import option.
Import Qe3 Qas.
Import asm.
Import list.
Import alist.
Import QcY.
Import ffi.
Import QLe Qkn QdB Qeu QcA Qcy Qf5 QjQ QEL QeD QOZ QVL QVv QGx Qfy QZX QUS QeX QZK QCN QyZ QMw Qxu QZb QZY QUf QZZ QQd Qiy.
Import Qe3 QZ9 QWU Qeg.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg0c input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yba,en)=(None,fin) ->lower<=clock fin ->Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya3 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y2y en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YJ _ _ C _ _ B)as Cb.
destruct(YeAa b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybq en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yj b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YSq en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y9p en bo arr idx w W(YMH input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya3 y bs pl rows n bo arr tx log builder/\Ywf y tx pins/\ YSq y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YGQ Ybs b Q Ycz).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBC b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
refine(YNv Ycz x Q Cx(fun _=>false)account_scan_writer(YeAb _ x Q Cx _)ltac:(intros q X;discriminate X)Ycz ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current).
unfold YuJ in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yp2 h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymr result top bs pl rows n bo arr tx log builder more rs zs/\ Ya3 result bs pl rows n bo arr tx log builder/\ Yrr result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFE tx cell pins a ->memory result a=memory u a) /\YMa u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMH input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeBo u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBe u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeD7 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YPi map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yst).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yst List.In];tauto. }
refine(YeCp start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDO start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9r x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya9 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4V u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9e h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDP h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybkl Ybs b Q outer_guard Ycz Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Yql mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya3 tail bs pl rows n bo arr tx log builder)by(change(Ya3(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Yql tail)by(change(Yql(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg0b start tail z bs pl rows n bo arr tx log buf cell directory floor val M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI).
pose proof(Ye4L m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(Ya3(Yj fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya3(Yj z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
- change(memory(Yj fin)cell=memory en cell);rewrite Last.
change(memory(Yj z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End QPS.
Module QZP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QaS Qby.
Import Parameters.
Import Qa7.
Import SourceSemantics.
Import lemmas.
Import QZ QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe Qrg QEL QYL QSB QeD QZl.
Import QZB.
Import QPS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition Yg0d k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then YhP else Ydx.
Example merge_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yg0d k))(functions guestAst) &&keeps_key k(Yg0d k)withdrawal_merge) [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg0e {F}(s t:state 64 F)bo arr idx:Ypi s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->YaK(w2n arr+128)(globals t) ->Ypi t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B&Gap&_&Fs)Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le&Sa&Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold Yl in*;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto.
Qed.
  End QZP.
Module QZ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag.
Import Parameters.
Import Qa7.
Import SourceSemantics.
Import lemmas.
Import QeB.
Import alignment.
Import extra.
Import option.
Import Qas Qt8.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe Qrg QEL QYL QSB QZl.
Import QZB.
Import QPS QZP.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example merge_bs_check:forallb(Qag.entry_ok(strlit "bs")Ydx)(functions guestAst)=true/\ keeps_key(strlit "bs")Ydx withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QZ5.
Module QbP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa8 Qat Qae QcP QbG Qa0 Qbh QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU Qad QT QN.
Import alignment.
Import Parameters.
Import Qeg Qat2 QaP Qcz QasS QatE QbV QGx QcA Qas QeN Qf5 QdB Qav4 Qaui Qauo Qaut Q47 Qatd Qate QLi.
Import QaM Qc7 ProtectedGlobal.
Import QaX.
Import SourceSemantics.
Import Qhf QbY Qfw Qbb Qauv.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Lemma Yg0f {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones b0 len0 ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder key 20 ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp(YdF(YbC bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Ye8c s(Y80(YC b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os&fs&O&Fs&Both&Sep).
destruct(YqU s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(YeCW s hp directory key segments(YMs records zones)_ bs pl rows n bo arr tx log builder os fs(Ye8h s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(YeA2 segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(YeA2 segments records zones b0 len0 a Prot A)).
Qed.
Theorem Yg0g {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv b0 len0:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybs b ->reached Ybs b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya3 u bs pl rows n bo arr tx log builder ->YcW u hp directory segments records zones ->Ymr u hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones b0 len0 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20) ->forall a,YC b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YJ _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5Q)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YPi)by(cbn[QGx.YPi map List.In]in*;tauto).
pose proof(Ye7F f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n Yy).
{ destruct Prot as((p&len&Seg&_) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo&Wide&Top);lia. }
set(frame:=Y80(YC b0 len0)(memory u)).
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeCj en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCk en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeCl en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeCm en u(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(Yg0f u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0 Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8c x frame)by(intros x Here;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeC1 false)x ->Ye8a x frame)by(intros x Here;apply Ye8d;exact(YeC8 cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
intros a In.
refine(YeCG start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(YeCS cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbP2.
Module QbP3.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qat Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qfq QPV Qac QbL QQu Qmu Qbb QaYU QTG QhV Qabu Qcq Qay QDn QtZ QdB Qiy QqE QauV QauX Qf5 Qaud QjQ Qauf QUf QcP QbG.
Import Qxu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem Yg0h {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YD bs in mapped s ->YcW s hp tab segments records zones ->Ya3 s bs pl rows n bo arr tx log builder ->Yrr s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->YxO segments buf 52 ->Ye9p records zones buf 52 ->w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\Yp2 hp segments records zones more records zones/\YcW t top tab more records zones/\ Ymr t top bs pl rows n bo arr tx log builder more records zones/\Ya3 t bs pl rows n bo arr tx log builder/\ Yrr t bs pl rows n bo arr tx log builder keybuf more records zones/\YMa s t bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall a,YC bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
refine(YeBR s t hp tab segments records zones buf rv(fun x stop more=>Ymr x stop bs pl rows n bo arr tx log builder more records zones/\ Ya3 x bs pl rows n bo arr tx log builder/\ Yrr x bs pl rows n bo arr tx log builder keybuf more records zones/\YMa s x bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\ (forall a,YC bo 72 a ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&Out).
assert(Keep:YdV x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ye9z x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y7a x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(YeBg x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y7a s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YeBg s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ye9z s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeBU u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd6M u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(YeBm u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- destruct(Yd6M u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
split.
2:{ intros a I.
assert(OutReg:YdF(YbC bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold YbC;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold YC in I;lia. }
intros a L E.
assert(Prefix:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbP3.
Module QbP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat QcP QbG Qa0 Qdi QbC QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab QT QpS QFO QVa QWU QMw QVW QJa Qe3 QeN QdB QjQ Qas QaD.
Import QZ9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg0i {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YPb off)s ->List.In off[24;8;40;16;48] ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YPb off,s)=(None,t) ->Ya3 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell/\ (forall a,YC bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGB off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaJ]))by(apply in_or_app;auto).
destruct(Ybq s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybq s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQ2 s t off bs tx(Yq source)(Yq target)(YJ _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yq target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yq target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yq source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yq source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeG9 initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcL parts records zones b n ->YcL more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YTE in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
+intros a I;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold YbC;right;right;right;left;left;right;left;auto.
Qed.
Theorem Yg0j {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial Yin s ->Ya3 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yin,s)=(Some(panSem.Return rv),t) ->exists mid,reached Yin s YUu mid/\ evaluate(YUu,mid)=(Some(panSem.Return rv),t) /\ Ya3 mid bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Yql s ->Yql mid) /\ (forall a,YC bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached Yin s Yin s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Yql s ->Yql s)by auto.
assert(OutW:forall a,YC bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaE p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yin s(YPb off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg0i initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K&KO);assert(E:Yql s ->Yql mid)by(intro Begin;exact(Yg0a initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));assert(WO:forall a,YC bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yin s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End QbP4.
Module QbP5.
Import Qay.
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
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab Qau Qa0.
Import alignment.
Import extra.
Import option.
Import Qe3 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe Qkn QdB Qeu.
Import Qf5 QjQ QlT QEL QOZ QLi QGx Qfy QZK QCN QyZ QZb QZY QUf QZZ QWZ QWU.
Import QbP4 QeN Qeg.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
  Definition Yg0k {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=exists hp segments records zones,YcW s hp directory segments records zones/\ Ymr s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones/\ Yrr s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones/\ Yw3 directory records zones floor/\floor<=w2n hp/\ YTE segments records zones bs tx buf cell/\ YcL segments records zones bo 88.
Lemma Yg0l {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yg0k s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&segments&records&zones&D&S&I&Fl&B&R&_);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma Yg0m {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->Yg0k s bs pl rows n bo arr tx log buf cell directory floor ->Yg0k t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Prot).
exists hp,segments,records,zones;split;[exact(YuU s t hp directory segments records zones Frame Dir)|].
split;[change(Ymr(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(YeBh s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.
  End QbP5.
Module QbP6.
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
Import extra.
Import option.
Import Qe3.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbP5 QVS Ql5 QeN.
Open Scope N_scope.
  Lemma Yg0n parts records zones prefix len b bytes:YcL parts records zones b bytes ->YcL(YeYk parts prefix len)records zones b bytes.
Proof. intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma Yg0o parts records zones prefix len r:YuV parts records zones r ->YuV(YeYk parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(Yg0n parts records zones prefix len b len0(Sep b len0 Seg)). Qed.
Theorem Yg0p {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n bo ->w2n bo+88<=floor ->Yg0k s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segs&recs&zones&Dir&Snap&Ix&Floor&Bound&Regions)Lo Hi.
destruct(YeYm s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia)Hi Bound)as(D&P).
set(prefix:=bo);set(len:=88)in*.
set(more:=YeYk segs prefix len)in*.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old&fresh&O&Fs&G&Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(Yg0o segs recs zones prefix len item(Sep item In)).
- split.
+intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r&N&W&Ord&R&A1&A2&Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(Yg0o segs recs zones prefix len r Sep))))))).
+split;[exact Floor|split;[exact Bound|split]].
*unfold YTE in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Yg0n _ _ _ prefix len _ _ A1)(conj(Yg0n _ _ _ prefix len _ _ A2)(conj(Yg0n _ _ _ prefix len _ _ A3) (conj(Yg0n _ _ _ prefix len _ _ A4)(Yg0n _ _ _ prefix len _ _ A5))))).
*exact P.
Qed.
End QbP6.
Module QbP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa8 Qat QcP QbG QbC QaT Qbl Qcq QZ QQ QJ Qab QU QT QN QEL QLi QqS.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yg0q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya3 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxm en bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(Ye9i en fin bs pl rows n bo arr tx log builder row(Yq item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New&Words&_).
split;[change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End QbP7.
Module QbP8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat QcP QbG Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf QY Qab Qac QU QT Qag QpS QeF QEL QLi QOZ.
Import SourceSemantics.
Import QXT Qqu QX2 Qj9 QcX Qhp QhG Qai Qan QcY Qah QaV.
Import QYj QbP7.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg0r input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->Ya3 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya3 t bs pl rows n bo arr tx log builder/\ forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cs.
destruct(Yqn block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- change(Ya3(Yj t)bs pl rows n bo arr tx log builder/\ forall b len a,YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory(Yj t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(Yg0q en fin bs pl rows n bo arr tx log builder addr val(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))ltac:(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Arg Fit ltac:(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New&Keep).
assert(Gb:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaG=Some(ValWord nib))by(rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp&xs&ys&H&Al&Max&BL&TL&_&_&_&_&_&_&Bounds).
split.
+change(Ya3(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(Yd6C input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_&_&Top).
pose proof(YkG before last a rv(YJ _ _(proj1 M)_ _ Full) (initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold YC in C;lia)Nb NibA SpA U P Read Time)Read)as W.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yj before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End QbP8.
Module QbP9.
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
Import QDs Qau Qa8 Qat QcP QbG Qa0 Qdi QaT Qbl Qcq QQ QJ Qab Qac QU QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag QatF QzR Qb2.
Local Abbreviation YhC:=(Yh1 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QXj Qnk Qdo QatG QatI QoL Qat Qag QatJ QIT Qb8m.
Theorem Yg0s {F}(s t:state 64 F)bs pl rows n bo arr tx log buf rv:mapped s ->Ya s(strlit "kb")buf ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YFg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ->w2n bo+72<=w2n arr ->w2n bo+72<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(YhC,s)=(Some(panSem.Return rv),t) ->forall a,YC bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp&old&fresh&H&Al&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
assert(Own:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(left;unfold YbC;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low&_&End).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(Ye7i false YhC s s t a buf hp rv M Fit _ H _ Max _(reached_root _ _)KB Run);try solve[unfold YC in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye0T false s en(proj1 M)Site)as(tab&key&value&Global&Tab&Key&Val).
destruct(YpQ Ybjp YhC s en setter(w2n hp)setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Heap&Grow&Limit).
destruct(Ye7w s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf M KB Fit Group(Ye7x _ _ _ _ _ _ _ _ _ _ _ Index)hp old fresh H B T Gr en tab h Site Global Heap)as(q&Address&Ready&Apart).
rewrite(proj2(Yai _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)Site)),Name in Global.
injection Global as<-.
assert(Tq:Ya en(strlit "t")(Yq q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(Yq q))by(rewrite Address;lia).
exact(Yf15 en fin h q key value val bo 72 a Ready Heap Limit(path_mapped _ _ _ _ M Site)Tq Key Val Do Low ltac:(lia)Early Cell).
Qed.
End QbP9.
Module QbPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qa8 Qat QcP QbG QaT Qcq QQ QG QJ Qab Qac QT QN QEL QOZ.
Import SourceSemantics.
Import QVf QX2 Qai Qan QcY Qah QaV QYj QeD Qav6 Qas.
Import alignment.
Import Parameters.
Import Qav8 QavB QjQ QdB Qf5 QeN Qeu Q8G.
Import extra.
Import asm.
Import Qbb QfR QaP QbP8 QavC Q8G QaV QbP9.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg0t input ctxt s0 k s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybw=Some(ValWord buf) ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y4l pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeCw s bs pl rows n bo arr tx log builder ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YC bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,YC bo 72 a ->memory x a=memory s a).
assert(OwnBo:YdF(YbC bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold YbC;right;right;right;left;left;right;left;auto).
refine(proj1(YeD4 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut ltac:(intros a _;reflexivity)_ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(YMr x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_&Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold YC in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(YaP _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(Yg0r input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib ltac:(lia)ltac:(lia)Gx Ax Fx Qx U P Ev Time)as(_&Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold YC in C;lia)ltac:(unfold YC in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
rewrite(Yg0s x y bs pl rows n bo arr tx log buf val(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End QbPA.
Module QbPB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qcq QZ QQ QG QJ Qaf QY QU QT QN Qag QEL QOZ.
Import SourceSemantics.
Import QVf Qai Qan QcY Qah QaV QeD QVL QVv QV2 Qks Qjb QbV Qcz Qfy QUq Qas.
Import alignment.
Import QjQ QdB Qf5 QeN Qeu.
Import Parameters.
Import extra.
Import asm.
Import QbPA.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg0u input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yba,en)=(None,fin) ->lower<=clock fin ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf u(w_ts w)pins ->Yrr u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YC bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ Cs _ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybw=Some(ValWord buf)).
{ rewrite(YeAk body u _ Ce Full),<-(YeAk body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaG Ytq Yba=true)Hit));exact Nib. }
destruct(Y9p en bo arr idx w W(YMH input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg0t input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye4Y pins Off)G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBG start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- pose proof(YaP _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End QbPB.
Module QbPC.
Import Qeg Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbV QU Qcz.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qau Qa0 Qat.
Import alignment.
Import QbC Qcq.
Import extra.
Import option.
Import Qe3 Qas.
Import asm.
Import list.
Import alist.
Import QcY.
Import ffi.
Import QLe Qkn QdB Qeu QeN QcA Qcy Qf5 QjQ QEL QeD QOZ QLi QVL QVv QGx Qfy QZX QUS QeX QZK QCN QyZ QMw QZb QZY QUf QZZ QQd Qiy QWU QbP2 QbP3 QbP4 QbP5 QbPB.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yin:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg0v input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yba,en)=(None,fin) ->lower<=clock fin ->Ya3 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf en(w_ts w)pins ->Yg0k en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya3 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\ (forall a,YC bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YJ _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(Y2y en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YJ _ _ C _ _ B)as Cb.
destruct(YeAa b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybq en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yao b tx 16(Yq item))by(change(Yao(Yj b)tx 16(Yq item));rewrite B0;exact Slot).
assert(Peer:YSq en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y9p en bo arr idx w W(YMH input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YD bs))in KeyLow.
change(w2n(YD bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YD bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoAfter:w2n(YD bs)+52<=w2n bo).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&BL0&LB0&_).
change(w_buf w=YD bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA0&AT0&_);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA1&_);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya3 y bs pl rows n bo arr tx log builder/\Ywf y tx pins/\ YSq y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ Yg0k y bs pl rows n bo arr tx log buf cell directory floor/\(forall a,YC bo 72 a ->memory y a=memory en a)).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Yg0m en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|intros;reflexivity]. }
assert(Step:YGQ Ybs b Q Ycz).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBC b x tx(Yq item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YJ _ _ Cb _ _ It)as Cx.
refine(YNv Ycz x Q Cx(fun _=>false)account_scan_writer(YeAb _ x Q Cx _)ltac:(intros q X;discriminate X)Ycz ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&OutU).
unfold YuJ in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(Yg0m(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&ProtBo).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yp2 h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymr result top bs pl rows n bo arr tx log builder more rs zs/\ Ya3 result bs pl rows n bo arr tx log builder/\ Yrr result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFE tx cell pins a ->memory result a=memory u a) /\YMa u result bs pl rows n bo arr tx log builder/\ (forall a,YC bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YMH input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(Yg0h u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write&_&OutG).
pose proof(YeBP input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeBe u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeD7 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(Yg0u input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YPi map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yst).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yst List.In];tauto. }
assert(Operand:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxm u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeDO start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yq q=Yq item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yq item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(Ye9r x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya9 x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct(YeCp start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yac _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)as(top&more&rs&zs&V1&V2&V3&V4&V5&V6&V7&V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(Yg0g start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88 M(Yac _ _ _ D)ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold YC in*;lia)). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&OutK).
split;[exact GroupResult|split;[exact(Ye4V u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(Yg0m result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(Ye9e h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|split].
*exact(YeDP h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions).
*exact(YZt h parts records zones more rs zs bo 88 ProtBo ltac:(lia)Progress). }
pose proof(Ybkl Ybs b Q outer_guard Ycz Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value& (Sm0&OutM)).
pose proof(Yg0l(Yj mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Yql mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya3 tail bs pl rows n bo arr tx log builder)by(change(Ya3(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Yql tail)by(change(Yql(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg0j start tail z bs pl rows n bo arr tx log buf cell directory floor val M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI&KO).
pose proof(Ye4L m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(Ya3(Yj fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya3(Yj z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
- change(memory(Yj fin)cell=memory en cell);rewrite Last.
change(memory(Yj z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(Yj fin)a=memory en a);rewrite Last.
change(memory(Yj z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(Yj tail)a=memory en a);rewrite EqTail;exact(OutM a I).
Qed.
End QbPC.
Module Q18.
Import Qbe Qay Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qby.
Import Parameters.
Import Qa7 Qbg QG QaA QQ QaY QY QaW Qdm.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QaD QeB QcJ Qab Qcg Qat.
Import alignment.
Import QhJ.
Import extra.
Import option.
Import Qcc Qas Qt8.
Import asm.
Import list.
Import alist.
Import QcY Qjb.
Import ffi.
Import Qc4 QjO QLe Qez QIT Qrg QjQ QEL QSv QXV QdO QYL QYU QYE Qun QSB QZA QZk QV2 QeD QKM QZl QOZ QvC QYZ QYk QSn QVL QVv QZB QYH QPS QZP QfQ QZ5 QbP6 QbPC.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Theorem Yg0w input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YiM u ->evaluate(YiM,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaG=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->YbT u bo arr pl rows n bs(pl+n2w 48)%w ->YbT u bo arr pl rows n bs(pl+n2w 56)%w ->YbT u bo arr pl rows n bs cell ->YbT v bo arr pl rows n bs cell/\Yl v bo 64=Yl u bo 64/\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(YTb YeYJ YiM start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0&out&_&Out&_&CallSite).
pose proof Whole as Run0.
destruct(YbM _ _ _ _ _ Run0 Logic.I)as(vs&pc&ls&sh&rv&t&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in*end.
assert(AtBody:reached YiM u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(YkA _ _ _ _ Whole)]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yyf u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
destruct(YaE Qc4.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yg0N start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w&suffix&stop&W&Passive).
destruct(Ytx start s mid lower M Base Fresh U P Cut0 New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yo by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yig _ _ _ _ New);exact Pls).
assert(At:reached wb s(match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
  assert(Key:w_buf w=YD bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YJ _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yai _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs')))by(rewrite(proj2(Yai _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yai _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfF(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YBR mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaT|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaT]).
destruct(YaE withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6a input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaG=Some(ValWord nibu))by(rewrite(proj2(Yai _ _(proj1 nibble_key_checked)YiM u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeDu start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YFg mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeBe mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg0A b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7r bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:Yg0A en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0Y bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s(panLang.Return(panLang.Const(n2w 0)))fin)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:Yg04 suffix stop en bo arr idx w).
{ apply(Yg0L suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4W en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaG=Some(ValWord nibu))by(rewrite(proj2(Yai _ _(proj1 nibble_key_checked)YiM u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)Ybw=Some(ValWord keybuf))by(rewrite(YeAk s en _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof Wen as(hpe&ae0&de0&ee0&He&Ale&Hie&SkE&JE&CapE&BsE&TsE&LoE&BLE&LBE&BAE&ATE&SpE&_&_&_&_&_&_&OutE&_&_&_&_&_&ApE&_).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(Yg0v input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor D(reached_trans _ _ _ _ _ _ Out Site)MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin(Yg0p en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)ltac:(lia)ltac:(lia))as(Gf&Cf&CellM&OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0[<-|[<-|[]]];apply OutM;unfold YC;rewrite Yo by(pose proof(w2n_lt arr);lia);lia. }
destruct(Y9p en bo arr idx w Wen(YMH input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:YFx en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(YeF9 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab&Rd).
exists hpe,(YD(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in*;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yap _ _ Closed(withdrawal_merge,en)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yap _ _ Closed(withdrawal_merge,en)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(OutF:Ypi fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf&_&_&Hf&_&Limf&_&TxHf&_).
apply(Yg0e en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
  assert(CellKeep:forall c,YbT u bo arr pl rows n bs c ->w2n YG<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(Yyf u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_&_&Ix' &hp' &dir' &parts' &recs' &zones' &kb' &fl' &Dir' &Views' &HF' &FR' &BN' &SkE' &BR' &CR' &KR' &SR').
destruct(YeDu start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl' M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR')BN' Bc SkE' BR' CR' KR' SR')as(tx' &log' &_&J0' &Al' &AB' &Fit' &Gr' &Cat').
pose proof Gr' as(h' &old' &fresh' &_&_&_&_&_&_&Ts0' &_).
rewrite Tw in Ts0';injection Ts0' as<-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ New);exact J0').
rewrite Jw in J1';injection J1' as<-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':YFg mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top&more&rs&zs&_&_&I&_).
exact(YeBe mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer kb')kb' more rs zs I). }
assert(In':Yg0A b bo arr idx w pl rows n kb' c dir' fl').
{ apply(Y7r bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':Yg0A en bo arr idx w pl rows n kb' c dir' fl').
{ exact(Yg0Y bo arr idx w pl rows n kb' c dir' fl' ltac:(lia)Bc' Fit' ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here In' Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' &_)) &Cen').
assert(KB':FLOOKUP(globals en)Ybw=Some(ValWord kb'))by(rewrite(YeAk s en _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BN').
destruct(Yg0c input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl' D(reached_trans _ _ _ _ _ _ Out Site)MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen' ltac:(lia)ltac:(lia))as(_&_&Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yo;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yo;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,YgA pl bo a ->memory fin a=memory en a).
{ intros a0[<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply Yo;pose proof(w2n_lt bs);lia).
refine(Yg0M input ctxt s0 k out bo arr idx w rows(w2n n)lower(pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P ltac:(rewrite Off;lia)ltac:(rewrite Off,<-Eq;lia)ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia)ltac:(rewrite Off;lia)b en 0 Here Wb Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(Yap _ _ Closed(withdrawal_merge,en)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(PayF:YeAJ fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold Yl;rewrite EarlyM by(unfold YgA;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold Yl;rewrite EarlyM by(unfold YgA;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(Yen7 en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx Geo Journal ltac:(rewrite SkE,KeyId;reflexivity)BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(YI _ _ _ _ Merge(YI _ _ _ _ Loop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(Yyf fin x bo arr pl rows n bs cell Mfin(Yke _ _ _ _ Done)Pfin)as Px.
split;[apply(Yyf x _ bo arr pl rows n bs cell(YI _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(Yj x)cell=memory u cell);rewrite(Yke _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(Yg0M input ctxt s0 k out bo arr idx w rows(w2n n)lower cell nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P CSp ltac:(now rewrite<-Eq)ltac:(rewrite KeyId in BLE;lia)NibC b en 0 Here Wb Rw ltac:(unfold b;apply YaT)Nw ltac:(lia)Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n YG)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
  assert(GE:Yl en bo 64=Word idx).
{ destruct OutE as(_&_&_&Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:Yl u bo 64=Word idx).
{ pose proof O as(_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&_&Fs) &_).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:YC bo 72(bo+n2w 64)%w)by(unfold YC;rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
unfold Yl in GE,GU|-*.
change(memory(Yj x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(Yke _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Q18.
Module QbPD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qrg Qcc QWu QbOg Q18 Qan QcY QaP QJ QU QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yg0x input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YiM u ->evaluate(YiM,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaG=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbT u bo arr pl rows n bs pivot -> (forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_&_&PlBs&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
pose proof(Yfzo u bo arr pl rows n bs pivot ltac:(lia)Cat)as Slots.
apply(holds_local assertion(memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:YbT u bo arr pl rows n bs cell).
{ apply(YeYr u bo arr pl rows n bs pivot cell Cat); [assert(104<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(Yg0w input ctxt s0 k u v lower bo arr pl rows n bs cell nib D U P At Run Cut Pl ltac:(lia)Limit Nib ltac:(lia)Sponge Before(Slots _(or_intror(or_introl eq_refl))) (Slots _(or_intror(or_intror eq_refl)))Word))).
Qed.
Import Qag1 QUB Qaa.
Theorem Yg0y input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YiM u ->evaluate(YiM,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaG=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbT u bo arr pl rows n bs pivot -> (forall cell,cells(Y9X descriptors mark count)cell ->memory v cell=memory u cell) ->holds(YdRr pl descriptors mark count)(memory u) ->holds(YdRr pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows(Apart&Count&Values).
split;[exact Apart|split].
- apply(Yg0x input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _ D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all:intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;pose proof Cat as((_&_&PlBs&_) &_);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local(Y9X descriptors mark count) (memory u) (memory v)Rows Values).
Qed.
End QbPD.
Module QbPE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa7 Qbg QaW Qag QG QY QJ Qaf QN QT Qd1 QlU Qno QcY Qjb Qks.
Theorem Yg0z input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)sys ->reached(Yh guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)YaG=Some(ValWord nib) /\FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:Yfu Yea YcQI YOX(Yh guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&nib&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(Y5P input ctxt s0 k st D Visit))P).
Qed.
End QbPE.
Module QbPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QG QY QJ Qaf SiteTracker QaP Qaq Qb8 Qak QN Qai Qrg QhR Qcf QCF QbPD Qag1 QUB Qcc QT Qey Qxv QU QaJ QAo QbPE Qh1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yg10 {F}(b s:state 64 F)site args:lreach YaO b site s ->YN site(strlit "process_withdrawals")args ->site=YiM.
Proof.
intros Path Call.
assert(Sites:List.filter(YZU(strlit "process_withdrawals"))(subs YaO)=[YiM])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(YZU(strlit "process_withdrawals"))(subs YaO))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma Yg11 {F}(s t:state 64 F)ret:evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(YOe(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma Yg12 {F}(s t:state 64 F)args p ls rt rv:code s=Yi ->YN YiM(strlit "process_withdrawals")args ->QJ.entry_call s(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->evaluate(YiM,s)=(None,set_locals(locals s)t).
Proof.
intros C[_ Args] (vs&A&L&T)E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_&&_)%bool in S;[injection S as<- _<-|discriminate S].
pose proof(Yg11 _ _ _ E)as ->.
unfold YiM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem Yg13 input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lreach YaO b site u ->YN site(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->YbT u bo arr pl rows n bs pivot -> (forall a,cells(Y9X descriptors mark count)a ->memory v a=memory u a) ->holds(YdRr pl descriptors mark count)(memory u) ->holds(YdRr pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:Ya u(strlit "pl")pl).
{ unfold Ya in*;rewrite(Yjq(strlit "pl")YaO b site u ltac:(vm_compute;reflexivity)Path);exact Pb. }
pose proof(Yg10 b u site args Path Here)as ->.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Path))as Visit.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(Yay _ _ _ _(Yaa _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(Yn4 input ctxt s0 k b lower D U P BTime At)as(pl0&bs0&bo0&count0&Bs0&Order&Floor&Pl0&_&_&_&Bo0&End&_).
unfold Ya in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as<-.
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Bo in Bo0;injection Bo0 as<-.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(Yg0z input ctxt s0 k en _ en D Inner(reached_root _ _))as(nib&Nu&Ns).
pose proof(Order nib Ns)as NibEnd.
exact(Yg0y input ctxt s0 k u(set_locals(locals u)v)lower bo arr pl rows n bs pivot nib descriptors mark count D U P Visit(Yg12 u v args _ ls rt ret C Here Entry Run)Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.
Import QdP.
Theorem Yg14 input ctxt s0 k b bo bs pl descriptors mark count allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) -> (forall u args p ls rt ret v,lreach YaO b YiM u ->YN YiM(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->exists arr rows n pivot,YbT u bo arr pl rows n bs pivot/\ (forall a,cells(Y9X descriptors mark count)a ->memory v a=memory u a)) ->let P:=fun u=>holds(YdRr pl descriptors mark count)(memory u)in YlF YaO b P(fun f=>allow f&&negb(bool_decide(f=strlit "process_withdrawals"))) ->YlF YaO b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(Yg10 b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr&rows&n&pivot&Prior&Words).
exact(Yg13 input ctxt s0 k b YiM u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count D U P At Path Here Entry Run(N.le_0_l _)Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End QbPF.
Module QbPG.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qae QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QbY QaX Qafd Qafm QG Qb7 Qae Qaf QgD Qg5 QY Qah Qaw Qef QaS0 Qafc.
Import SourceSemantics.
Import Qafu Qafw Qag QaM Qez QaZ6 QaE QaX QeE Qcx Qaj QafQ Qafk QcZ.
Lemma Yg15 input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyo h ->exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\Yn h hp/\ w2n log+YP<=w2n hp<=w2n Yy.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct header_scan_checked as(U&Check&Read).
destruct(YeW _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(YJ _ _(proj1 M)_ _ Origin)as C.
destruct(YzB start st M(Yac _ _ _ D)Origin)as(buf&log&hp& (Sk&J&Cap&H) &_&Fit).
destruct(YfM _ _ _ _ _(YtA _ _ _ _ _ _ _ U Check C Route))as(t&Run&Mg).
pose proof(Ygp _(@YhH _)_ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold Yn;rewrite G;auto.
Qed.
Theorem Yg16 input ctxt s0 k en fin ret rows descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ygo en ->evaluate(Ygo,en)=(Some(panSem.Return ret),fin) ->reached Ygo en YNj rows ->FLOOKUP(globals rows)YYQ=Some(ValWord descriptors) ->exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+YP<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQf start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq);subst en.
destruct(Yg15 input ctxt s0 k h D To)as(log&hp&J&H&Fit).
destruct(YdR8 true _ fin rows hp ret(path_mapped _ _ _ _ M At)H(proj2 Fit)Run Hit)as(dst&arr&R&W&Hd&Up&_);change(FLOOKUP(globals rows)YYQ=Some(ValWord arr))in W.
rewrite Array in W;injection W as<-.
exists log;split;[|lia].
rewrite(Yap _ _(proj2(proj1 journal_globals_fixed))(Ygo,_) (YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run);exact J.
Qed.
Theorem Yg17 input ctxt s0 k block site caller descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Yi8 block ->lreach Yi8 block site caller ->FLOOKUP(globals caller)YYQ=Some(ValWord descriptors) ->exists log,w2n log+YP<=w2n descriptors/\ forall p s,reached Yi8 block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRe start block M At)as(before&A&Edge).
destruct(YdRY start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&_).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(YdRC input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&_).
pose proof(YdQy en rows caller h fin ret site(YJ _ _(proj1 M)_ _ En)Hit Whole(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as<-.
destruct(Yg16 input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log&Log&Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))constructor_tail resumed p s(YJ _ _(proj1 M)_ _ Resume)eq_refl(reached_trans _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End QbPG.
Module QbPH.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import Qa8 Qat.
  Definition Yg18(row:table_instance)(a:word 64):Prop:=exists b n,YV row b n/\YC b n a.
End QbPH.
Module QbPI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaK Qxm Qau.
Open Scope N_scope.
Import Qanr QoL QcN Qae QZ Qlc Qfk Qa8 Qao5 Qg6 QbPH.
Definition Yg19(ws:word 64) (hi:N) (bs a:word 64):Prop:=a=ws \/ (hi<=w2n a/\w2n a+8<=w2n ws) \/a=(bs+n2w 32)%w \/a=(bs+n2w 72)%w.
Theorem Yg1A {F}(start s t:state 64 F)old next ws lo hi bs storage after index:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y5g start s old ws lo hi bs storage ->YdsP s ->Yq after=Yq storage ->Ybi t next after ->Yau after=20 ->Yao s bs 72(Yq index) ->YaS t next index ->Yau index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg19 ws hi bs a ->memory t a=memory s a) ->Yjf start t.
Proof.
intros Hp(Grow&Max)Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_&Floor&Room&Hi&Fit&Ws&Registry&Bs&BsFit&_&S&_&_&Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off[->| ->];apply Keep;unfold Yg19;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->Yao s bs off tab ->Yao t bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite D|unfold Yl;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold Y5g.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(YIb start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+exists next,index;exact(conj Hp(conj(Field 72 _(or_intror eq_refl)IndexSlot)(conj Index Width))).
+split;[rewrite Addr;exact(Field 32 _(or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(YdsT s t W B);[|exact Order].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yl in*;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem Yg1B {F}(start s t:state 64 F)old next ws lo hi bs storage index:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y5g start s old ws lo hi bs storage ->YdsP s ->Yao s bs 72(Yq index) ->YaS s old index ->Yau index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg19 ws hi bs a \/Yg18 storage a \/Yg18 index a ->memory t a=memory s a) ->Yjf start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&Ready&Size&_).
apply(Yg1A start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Yma s t old next _ _ _(table_lanes storage)_ Content(proj1 Range)Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(Yrw t old next index(proj1 Range));apply(YeU s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End QbPI.
Module QbPJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaK Qg2 Qau.
Open Scope N_scope.
Import Qanr QZ Qa8 Qg6 QaT QbPI Qbh Qbl Qcq Qae.
Definition Yg1C {F}(s:state 64 F)hp bs:=exists x,Yao s bs 32(Yq x) /\Yau x=20/\Ybi s hp x.
Lemma Yg1D {F}(s:state 64 F)hp bs old:List.Forall2(YaV s bs)(block_rows++[YaJ])old -> (forall x,List.In x old ->Ybi s hp x) ->Yg1C s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(YaV s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->exists x,List.In x xs/\Yao s bs 32(Yq x) /\Yau x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z&Zin&Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x&In&Slot&Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.
Theorem Yg1E {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:Yn t next ->Ya3 t bs pl rows n bo arr tx log builder ->Yg1C t next bs.
Proof.
intros Hp(hp&oldrows&fresh&Ptr&Al&Lim&BsRange&TxRange&Bs&Tx&Reps&_&_&Group&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
apply(Yg1D t next bs oldrows Reps);intros x H.
destruct(Y6K t next _ _ Group)as(Items&_);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem Yg1F {F}(start s t:state 64 F)old next ws lo hi bs storage:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y5g start s old ws lo hi bs storage ->YdsP s ->Yg1C t next bs ->YcO t bs ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg19 ws hi bs a ->memory t a=memory s a) ->Yjf start t.
Proof.
intros Hp Grow Layout Order(x&Slot&Width&Ready) (ht&index&Ht&Idx&Link&IdxSize)D Byte W B Keep.
unfold Yn in Hp,Ht;rewrite Hp in Ht;injection Ht as<-.
assert(Back:forall off tab,(off=32 \/off=72) ->Yao t bs off tab ->Yao s bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite<-D|unfold Yl in*;rewrite Keep in V;[exact V|unfold Yg19;destruct O as[->| ->];auto]]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&_& (_&Field) &_).
destruct(Back 32 _(or_introl eq_refl)Slot)as(_&New);rewrite Field in New;injection New as Eq.
exact(Yg1A start s t old next ws lo hi bs storage x index Hp Grow Layout Order(eq_sym Eq)Ready Width(Back 72 _(or_intror eq_refl)Idx)Link IdxSize D Byte W B Keep).
Qed.
End QbPJ.
Module QbPK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaK Qau.
Open Scope N_scope.
Import QoL Qfk Qa8 Qat Qaa Qg6 QbPH QaT QbPI Qbl Qce Qcq Qae.
Import alignment.
Import QT Qg7 Qaa Qat Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbG QcP QbC Qcy Qay Qbb.
Theorem Yg1G {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder(buf:word 64) (size:N):YdF(YbC bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 ->Ya3 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)size ->Yjf start s ->Yjf start t.
Proof.
intros Scratch Size(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Low Gl D Byte W((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaJ]) ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybq s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y6K s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya9 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaJ index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:Yn t hp)by(unfold Yn;now rewrite Gl).
apply(Yg1B start s t hp hp ws lo hi bs storage index Next ltac:(lia)Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr[Control|Rows].
- apply W;left;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->Yg18 item addr ->memory t addr=memory s addr).
{ intros item In(b&len&Seg&C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold YU in Apart;unfold YC in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End QbPK.
Module QbPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qaa QbG Qa0 Qdi QaT Qbl Qcq QQ QJ Qab QU QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qaru Q8G ProtectedGlobal QOZ QaP.
Import QbPK Qg6.
Theorem Yg1H {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:YBH p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(YMr s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg1G start s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf 64);try assumption;try lia.
- left;unfold YbC;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YuO k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End QbPL.
Module QbPM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaK Qau.
Open Scope N_scope.
Import QoL QZ QU Qfk Qa8 Qat Qaa Qg6 QaT QbPI Qbl Qce Qcq Qae.
Import alignment.
Import QT QQ Qg7 Qaa QU Qat Qag Qoq Qgr Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcw Qa0 QbG QcP Qhk QbC Qcy.
Theorem Yg1I {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Member Slot M T K V Fit Query Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaJ]) ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybq s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y6K s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya9 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaJ index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(Ybq s tx _ _ row Tx Member)as(pre&item&post& -> & ((_&Field) &Size&_)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(Ycxt s t hp owns(old++pre)item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(stop&a&P&Align&Span&Kept&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg1B start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(Yap _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold YbC;right;right;right;right;right;auto|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&S&C)|(b&len&S&C)];apply(Keep b len addr);try exact C;right; [exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End QbPM.
Module QbPN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QZ QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbC QeF QbPM.
Theorem Yg1J {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:Ya3 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Yjf start s ->Yjf start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&old&fresh&Ptr&Al&Lim&Room&_&_&Ts&_&Tx&_).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:Yl en tx(record_offset spec)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset spec)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(Yui start fin t Exit).
exact(Yg1I start en fin bs pl rows n bo arr tx log builder spec(Yq item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia) (Yyw bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(Yui start s en Entry Own)).
Qed.
End QbPN.
Module QbPO.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad Qan Qg2 Qau.
Open Scope N_scope.
Import QoL QcN QZ QU Qlc Qfk Qa8 Qat Qaa Qg6 QaT QbPI Qbl Qce Qae.
Import alignment.
Import QrE Qlc QT QbPJ Qx7 Qad8 QQ Qg7 Qaa QU Qat Qag Qoq Qgr Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yg1K {F}(start s t:state 64 F)bs hp item key value ret:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,Yn t stop ->Yg1C t stop bs) ->Yn s hp ->Yao s bs 72(Yq item) ->YaS s hp item ->Yau item=20 ->YLp(Yq item)(array_order(table_arrays_at item))(Yc5(table_arrays_at item))key hp(Yau item) ->mapped s ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
assert(After:exists target,Yq target=Yq item/\Yau target=Yau item/\YaS t stop target).
{ destruct(YdEn s t hp item key(Word value)ret R H Al Lim Rel M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(Yrw t hp stop item(proj1 Grow)Same)]].
- unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaS _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
pose proof(proj1 R)as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Lay&_).
destruct(YdEm s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep&Fit).
pose proof(YdBR s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,Yg19 ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells(n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia.
- destruct Lay as((NL&NE&_) &KL&KE&_);unfold YoM,YU;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcO t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yl;rewrite Control;[exact S|unfold Yg19;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg1F start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Storage stop Ptr)Linked D Byte);[| |exact Control].
- exact(Yap _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbPO.
Module QbPP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qau.
Open Scope N_scope.
Import QoL QcN QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq Qae.
Import alignment.
Import QT QbPJ QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QvQ QqS QbPO QoL.
Local Abbreviation mark:= (Yh guestFn_record_pre_state_read).
Theorem Yg1L {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya3 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(YpW s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
destruct(Yd3m s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After&_).
apply(Yui start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Se:Yao en bs 72(Yq item))by(change(Yao(Yj en)bs 72(Yq item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
apply(Yg1K start en fin bs hp item key(n2w 1)rv Bg Al Lim);try assumption.
- intros stop P;apply(Yg1E fin stop bs pl rows n bo arr tx log builder P).
change(Ya3(Yj fin)bs pl rows n bo arr tx log builder);rewrite<-Exit;exact After.
- exact(YiL s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(Yui start s en Entry Own).
Qed.
End QbPP.
Module QbPQ.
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
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC QZG QZg Q5q.
Import QmQ Qc8.
Import QpS QeF.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QpL.
Local Abbreviation optional_tail:=(YnI(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Definition block_lookup_tail:=YnI pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import QcX QaRJ.
Local Abbreviation opttail:=(YnI(Yh guestFn_get_account_optional)).
End QbPQ.
Module QbPR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM QaV QMM QvQ QbPN QbPP Qj9 QGh QcX QbPQ QaD QJ QaY.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Theorem Yg1M {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:let group:=fun u=>Ya3 u bs pl rows n bo arr tx log builder in mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall before last v,reached opt s after_block_read before ->Ya before(strlit "addr")addr ->group before ->Yjf start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yjf start last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,Yj z=Yj u ->group u ->group z).
{ intros u z E G;change(group(Yj z));rewrite E;exact G. }
destruct(YaE(Yec 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(proj1(Yd66 s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(Yg1J start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YnI opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3N _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(Yui start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(Yd66 m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(Yg1J start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again(Yui start u m Frame Ru))as Rz.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yig _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(Yqn _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(Yui start z t(eq_trans Final Same)Rz).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(Yd3m en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(Yg1L start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record(Yui start z en Entry Rz))as Rf.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(Yui start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(Yui start f before Exit Rf)End Time)).
Qed.
End QbPR.
Module QbPS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab QaK Qau.
Open Scope N_scope.
Import QoL Qbi Qfk Qa8 Qat Qaa Qg6 QbPH QaT QbPI Qbl Qce Qae.
Import alignment.
Import QN QT Qg7 Qaa Qat Qag Qoq Qgr Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import SourceSemantics.
Import Qcv QG QJ Qaf QhG Qhp QcX Qbi Qd1 QcY Qai.
Lemma Yg1N {F}(s:state 64 F)hp row a:Ybi s hp row ->Yg18 row a ->w2n(Yq row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(Base&Width&Wide&Content)(b&len&Seg&Cell).
pose proof(YcI s hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Top).
destruct Content as(_&_&_&_&_&pos&idx&live&slots& ((NL&NE&_) &KL&KE&_) &_).
unfold YC in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yg1O input ctxt s0 k en last nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Yjf start en ->Yjf start last.
Proof.
intros D start At Initial Nib Prior Saved Run((hp&ws&lo&hi&bs&storage&H&Layout) &Order).
pose proof Layout as(Lim&_&Floor&Hi&WsEnd&Ws&Registry&Bs&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&StLow&ILow);specialize(ILow _ Ix).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Initial).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YJ _ _ Cs _ _ At).
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1B start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yap _ _(proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(YkG en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;destruct Where as[[->|[(L&U)|[->| ->]]]|[Storage|Index]];try rewrite Yo by(pose proof(w2n_lt hp);lia);try pose proof(Yg1N en hp storage a Ready Storage);try pose proof(Yg1N en hp index a(proj1 Link)Index);lia.
Qed.
End QbPS.
Module QbPT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaK Qau.
Open Scope N_scope.
Import QoL QcN QZ Qfk Qa8 Qat QaT Qbl Qce Qcq Qae.
Import alignment.
Import QT Qg7 Qat Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbC Qcy QbO QoK QNZ Qgl QLi.
Theorem Yg1P {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yao s bs 72(Yq row) ->YaS s hp row ->Yau row=20 ->Yxm s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->let a:=table_arrays_at row in YpV(Yq row)hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride row)key 20.
Proof.
intros(top&old&fresh&Ptr&A&High&BF&TF&Bs&Ts&Bl&Tx&ND&Group&Bounds)H(_&Slot)R Width Query Fit a.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybq s bs _ _ YaJ Bl ltac:(apply in_or_app;right;now left))as(pre&item&post&E& ((_&S) &_)).
change(Yl s bs 72=Word(Yq item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(Y6K s hp _ _ Group)as(IG&_).
assert(Eq:row=item)by(apply(Ya9 s hp hp row item(proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->Yav(YV q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq row)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_&_&_&_&_&_&_&_&pos&nxt&live&slots&Lay&_).
pose proof Lay as(_&_&_&_&Size&_);rewrite Width in Size.
apply YbmE;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
pose proof(Ydo s hp q b len(proj1(proj1 Group q ltac:(apply in_or_app;now right)))Seg);unfold YC in Cell;lia.
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
destruct(proj1(YfK _ _)(Away q J)b len Seg)as(Hd&Ks&Ns&Os).
unfold YbmC;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End QbPT.
Module QbPU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan Qg2 Qau.
Open Scope N_scope.
Import QoL QcN QZ QU Qlc Qfk Qa8 Qat Qaa Qg6 QaT QbPI Qbl Qce Qcq Qae.
Import alignment.
Import QrE Qlc QT QbPJ QQ Qg7 Qaa QU Qat Qag Qoq Qgr Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QJw QbPT QLi QbG.
Theorem Yg1Q {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder hp item key value ret:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yao s bs 72(Yq item) ->YaS s hp item ->Yau item=20 ->Yxm s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros Active H Slot R Size Query Fit M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Active as(front&_&_&Ptr0&Al&Lim&_&_&Bs&_).
unfold Yn in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
pose proof(Yg1P s bs pl rows n bo arr tx log builder hp item key Active H Slot R Size Query Fit)as Q.
destruct(Ye9i s t bs pl rows n bo arr tx log builder YaJ(Yq item)key value ret M Active ltac:(apply in_or_app;right;now left) (proj2 Slot)T K V Fit Query Run)as(New&Words&Counts).
assert(After:exists target,Yq target=Yq item/\Yau target=Yau item/\YaS t stop target).
{ destruct(YeIc s t hp item key value ret R H Al Lim ltac:(rewrite Size;exact Q)M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(Yrw t hp stop item(proj1 Grow)Same)]].
- unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaS _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
assert(Control:forall a,Yg19 ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Words(n2w 88)(w2n bs+80-88)a).
- left;unfold YbC;right;right;right;right;right;auto.
- unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcO t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yl;rewrite Control;[exact S|unfold Yg19;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg1F start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Yg1E t stop bs pl rows n bo arr tx log builder Ptr New)Linked D Byte);[| |exact Control].
- exact(Yap _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbPU.
Module QbPV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qau.
Open Scope N_scope.
Import QoL QcN QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq Qae.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QqS QbPO QoL.
Local Abbreviation mark:= (Yh guestFn_record_pre_state_read).
Import QLi QbPU.
Theorem Yg1R {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya3 s bs pl rows n bo arr tx log builder ->mapped s ->Yxm s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->Yjf start s ->Yjf start t.
Proof.
intros Active M Query Fit Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(YpW s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
apply(Yui start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Se:Yao en bs 72(Yq item))by(change(Yao(Yj en)bs 72(Yq item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Q:Yxm en bs pl rows n bo arr tx log builder key 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder key 20);rewrite Entry;exact Query).
exact(Yg1Q start en fin bs pl rows n bo arr tx log builder hp item key(n2w 1)rv Ge Pe Se(YiL s en hp item Entry Row)Size Q Fit Me T K V Body(Yui start s en Entry Own)).
Qed.
End QbPV.
Module QbPW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL QU Qfk Qa8 Qao5 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QT QQ Qg7 QU Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeF QbPM QbPN QbPP Qj9 QGh QcX QbPQ Qaf QJ.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Import SourceSemantics.
Import QY Qah Qac QbPR QbPE QbPS QG Qai.
Local Abbreviation withdraw:= (Yh guestFn_process_withdrawals).
Import QLi QbPV.
Theorem Yg1S input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start withdraw entry ->reached withdraw entry block_lookup_tail s ->Ya3 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxm s bs pl rows n bo arr tx log builder addr 20 ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros D start Root At G Addr Fit Query U P Run Own.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Lookup.
destruct(Yqn block_lookup_tail s s t addr rv(reached_root _ _) (YJ _ _(proj1 M)_ _ Lookup)Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exact(Yui start s t Fr Own).
- assert(Ge:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Yxm en bs pl rows n bo arr tx log builder addr 20)by(change(Yxm(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
pose proof(Yg1R start en fin bs pl rows n bo arr tx log builder addr val Ge(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Lookup Visit))Q Fit Arg Mark(Yui start s en Eq Own))as R.
destruct(Yg0z input ctxt s0 k entry _ before D Root(reached_trans _ _ _ _ _ _ At Reach))as(nib&Now&Initial).
exact(Yui start last t Exit(Yg1O input ctxt s0 k before last nib rv D(reached_trans _ _ _ _ _ _ Lookup Reach)Initial Now U P Read(Yui start fin before Back R))).
Qed.
End QbPW.
Module QbPX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaK Qau.
Open Scope N_scope.
Import QoL Qfk Qa8 Qat Qaa QbPH QaT QbPI Qbh Qbl Qce.
Import alignment.
Import QT Qg7 Qaa Qat Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbC Qcy Qbh.
Section Protect.
Context {F:Type}(s:state 64 F)(hp ws:word 64)(hi:N)(bs:word 64)(storage index:table_instance).
Lemma Yg1T old fresh owns(covered:word 64->N->Prop):List.Forall2(YaV s bs)(block_rows++[YaJ])old ->Yd6 s hp owns(old++fresh) ->Yao s bs 32(Yq storage) ->Ybi s hp storage ->Yao s bs 72(Yq index) ->Ybi s hp index ->w2n YG<=hi ->hi<=w2n ws ->w2n ws+8<=w2n bs ->w2n bs+80<=w2n hp ->covered(n2w 88)(w2n bs+80-88) -> (forall r b len,List.In r old ->YV r b len ->covered b len) ->forall a,Yg19 ws hi bs a \/Yg18 storage a \/Yg18 index a ->exists b len,covered b len/\YC b len a.
Proof.
intros Block Group St Ready Ix Link Floor Hi Early BsFit Prefix Segments.
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaJ]) ->Yao s bs(record_offset spec)(Yq peer) ->Ybi s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybq s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y6K s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Ya9 s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaJ index);[apply in_or_app;right;now left|exact Ix|exact Link]).
intros addr[Control|Rows].
- exists(n2w 88),(w2n bs+80-88);split;[exact Prefix|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct Rows as[(b&len&Seg&Cell)|(b&len&Seg&Cell)];exists b,len;split;try exact Cell; [exact(Segments storage b len StIn Seg)|exact(Segments index b len IxIn Seg)].
Qed.
End Protect.
End QbPX.
Module QbPY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qad Qau.
Open Scope N_scope.
Import QoL Qfk Qa8 Qat Qg6 QaT QbPI Qbh Qbl Qce Qae.
Import alignment.
Import QT Qg7 Qat Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 Qbh QbPX.
Theorem Yg1U {F}(start s t:state 64 F)hp stop bs old fresh owns(protected:word 64->N->Prop):Yn s hp ->Yn t stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->Yd6 s hp owns(old++fresh) ->protected(n2w 88)(w2n bs+80-88) -> (forall r b len,List.In r old ->YV r b len ->protected b len) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall b len a,protected b len ->YC b len a ->memory t a=memory s a) ->Yjf start s ->Yjf start t.
Proof.
intros H P Span Bs Block Group Prefix Sep Dom Byte Ws1 Bs1 Keep((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
apply(Yg1B start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte Ws1 Bs1).
intros a Cell;destruct(Yg1T s hp ws hi bs storage index old fresh owns protected Block Group St Ready Ix(proj1 Link)ltac:(lia)Hi Early BsFit Prefix Sep a Cell)as(b&len&R&In).
exact(Keep b len a R In).
Qed.
End QbPY.
Module QbPZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDs Qau Qa8 Qat Qaa QcP QbG Qa0 Qdi QaT Qbl Qcq QQ QG QJ Qaf Qab QU QT Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qaru QOZ Qeg QaP Qag QG Qu6 Qav Qa7 QzR.
Local Abbreviation YhC:=(Yh1 false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QmV QXj QatG QatI QoL Qat Qag QatJ QauY QauZ Qe6 QkC QjA Qaub QIT QauQ QdB QD2 QbPY Qg6 Qoq Qgr.
Example alloc_preserves_replay_globals:keeps_key(strlit "ws")Ynv YhC=true/\ keeps_key(strlit "bs")Ydx YhC=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg1V {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf rv:let region:=BuilderKeyBuffer buf in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YhC s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Ya3 s bs pl rows n bo arr tx log region ->YFg s bs pl rows n bo arr tx log region buf ->evaluate(YhC,s)=(Some(panSem.Return rv),t) ->Yjf initial s ->Yjf initial t.
Proof.
intros region M Base Root Low Before Hi Align KB(hp&old&fresh&H&A&Max&BL&TL&Bs&Ts&B&T&Unique&Gr&Bounds)Index Run.
destruct(Index hp old fresh H B T Gr)as(r&Global&Width&Order&Ready&Apart&Scratch).
set(owns:=YOg bs tx(old++fresh)).
assert(Sep:Yav(Yvf owns buf)r).
{ intros b k c len[O|O]Seg;[exact(Apart b k c len O Seg)|exact(Scratch b k c len O Seg)]. }
assert(Range:forall b k,Yvf owns buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L&W&Wide&Content);exact(YhM s hp _ _ _ _ Content L Wide b k Seg).
- unfold sourceBase in Low;lia. }
destruct(YeBb initial s t hp r buf rv owns M Base Root H A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)as(top&arrays&Ptr&Al&Span&New&Away&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yg1U initial s t hp top bs old fresh _ owns H Ptr Span Bs B Gr(or_introl(conj eq_refl eq_refl))_ D Byte _ _ _).
- intros q b k In Seg;right;right;exists q;split;[apply in_or_app;auto|exact Seg].
- exact(Yap _ _(proj1 decoder_keeps_ws)(YhC,s)(YJ _ _(proj1 M)_ _ Root)(proj1 alloc_preserves_replay_globals)_ _ Run).
- exact(Yap _ _(proj1 block_pointer_after_init)(YhC,s)(YJ _ _(proj1 M)_ _ Root)(proj2 alloc_preserves_replay_globals)_ _ Run).
- intros b k x O Cell;apply(Words b k x O Cell);unfold YC in Cell.
destruct O as[(-> & ->)|[(-> & ->)|(q&In&Seg)]].
+change(w2n(n2w 88:word 64))with 88 in Cell;unfold sourceBase in Low;lia.
+lia.
+assert(Buf:YdF(YbC bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold YbC,region;cbn[builder_base YqX];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YU in*;lia.
Qed.
End QbPZ.
Module QbPa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QQ QG QJ QY Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEL.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QVf QX2 Qj9 QcX Qai Qan QcY Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QXj QYj QX3 QeD QcX Qav6 Qav7 QatJ QatG Qau Qas.
Import alignment.
Import Parameters.
Import Qav8 Qav9 QavB QjQ QWZ QdB Qf5 QeN Qeu QUf QavC QbPL QbPW QbPZ Qg6 Qao5.
Theorem Yg1W input ctxt s0 k entry s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(Yh guestFn_process_withdrawals)entry ->reached(Yh guestFn_process_withdrawals)entry index_body s ->FLOOKUP(globals s)Ybw=Some(ValWord buf) ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y4l pins ->Ya3 s bs pl rows n bo arr tx log builder ->Ywf s tx pins ->Yrr s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymr s hp bs pl rows n bo arr tx log builder segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeCw s bs pl rows n bo arr tx log builder ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->Yjf start s ->Yjf start t.
Proof.
intros D start builder Root At KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YeD4 input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins 0 rv hp directory segments records zones floor(Yjf start)D Full KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run(N.le_0_l _) (Yui start s(Yj s)eq_refl Own))as Transfer.
apply(Yui start(Yj t)t eq_refl).
refine(proj1(Transfer _ _ _)).
- intros p x y Piece Mx Key Active Do O;apply(Yui start y(Yj y)eq_refl).
exact(Yg1H start x y p buf bs pl rows n bo arr tx log Piece Mx Key Low Hi Active Do(Yui start(Yj x)x eq_refl O)).
- intros x y addr val Visit Active Arg Fit Q Read O;apply(Yui start y(Yj y)eq_refl).
exact(Yg1S input ctxt s0 k entry x y bs pl rows n bo arr tx log builder addr val D Root(reached_trans _ _ _ _ _ _ At Visit)Active Arg Fit Q U P Read(Yui start(Yj x)x eq_refl O)).
- intros x y val Visit Key Active Ix Alloc O;apply(Yui start y(Yj y)eq_refl).
refine(Yg1V start x y bs pl rows n bo arr tx log buf val M(Yac _ _ _ D)(reached_trans _ _ _ _ _ _ Full Visit)_ Low Hi Align Key Active Ix Alloc(Yui start(Yj x)x eq_refl O)).
change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia.
Qed.
End QbPa.
Module QbPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qa0 Qdi QaT Qbl Qcq QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEL.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QOZ.
Import SourceSemantics.
Import QXT QVf QX2 Qj9 QcX Qai Qan QcY Qah.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QYj QX3 QcX QXj QZL QVL QVv QV2 Qks Qjb QeD Qeg QbV Qcz QEL Qai Qag Qfy Qav8 QUq Qas.
Import alignment.
Import QavC QjQ QdB Qf5 QeN Qeu QUf QbPa Qg6.
Theorem Yg1X input ctxt s0 k body en w pl rows n bo arr idx buf(cell:word 64)pins nib b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Yba en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached Yba en Ybs b ->reached Ybs b Ycz x ->reached Ycz x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywf u(w_ts w)pins ->Yrr u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcL segments records zones buf 64 ->Yw3 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->Yjf start u ->Yjf start z.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor Own.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ Cs _ _ Root)as Ce;pose proof(YJ _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybw=Some(ValWord buf)).
{ rewrite(YeAk body u _ Ce Full),<-(YeAk body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaG Ytq Yba=true)Hit));exact Nib. }
destruct(Y9p en bo arr idx w W(YMH input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg1W input ctxt s0 k body u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins val hp directory segments records zones floor D Root Full Key Ni NL Floor Before ltac:(lia)Align Hi(Ye4Y pins Off)G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run Own).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBG start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
Qed.
End QbPb.
Module QbPc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qau.
Open Scope N_scope.
Import QoL Qfk Qa8 Qg6 QaT Qbl Qce Qcq.
Import alignment.
Import QT Qg7 Qa8.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QhV Qay Qbb QbPK.
Theorem Yg1Y {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder:let buf:=YD bs in Ya3 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yjf start s ->Yjf start t.
Proof.
intro buf;apply(Yg1G start s t bs pl rows n bo arr tx log builder buf 52).
- exact(active_key_region bs pl rows n bo arr tx log builder).
- lia.
Qed.
End QbPc.
